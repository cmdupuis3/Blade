// Tests of the package's own client and framing, against scripts/fake-serve.js
// rather than a compiler: `npm test` in this directory, or
// `node scripts/client-test.js`. Nothing here needs Blade to be built.
//
// What is pinned:
//   - the NDJSON decoder and the display stream scanner: framing across chunk
//     boundaries, and work that stays linear in the length of one line;
//   - one request at a time: a timeout runs from the moment a request is
//     written, and a request that outlives it fails alone;
//   - the failure count: cleared by an answered request, never by a ping;
//   - stream errors after the process has gone do not reach the host;
//   - dispose(): rejects what is waiting and leaves a client that works.

"use strict";

const fs = require("fs");
const os = require("os");
const path = require("path");
const { createClient } = require("../client");
const proto = require("../serveProto");
const display = require("../display");

let failed = 0;
let passed = 0;
function ok(cond, what) {
  if (cond) {
    passed++;
    console.log(`ok   ${what}`);
  } else {
    failed++;
    console.log(`FAIL ${what}`);
  }
}

const uncaught = [];
process.on("uncaughtException", (e) => uncaught.push(e));
process.on("unhandledRejection", (e) => uncaught.push(e));

const wait = (ms) => new Promise((r) => setTimeout(r, ms));
const FAKE = path.join(__dirname, "fake-serve.js");

/** A client over the fake server, its log lines, and the server's own log. */
function fake(env) {
  const logFile = path.join(
    os.tmpdir(),
    `blade-fake-serve-${process.pid}-${Date.now()}-${Math.random().toString(36).slice(2)}.log`
  );
  fs.writeFileSync(logFile, "");
  const lines = [];
  const client = createClient({
    findCompiler: () => process.execPath,
    args: [FAKE],
    env: () => ({ ...process.env, FAKE_LOG: logFile, ...(env || {}) }),
    output: { appendLine: (l) => lines.push(l) },
  });
  const serverLog = () => fs.readFileSync(logFile, "utf8").split("\n").filter(Boolean);
  const spawns = () => serverLog().filter((l) => / spawn$/.test(l)).length;
  const cleanup = () => {
    client.dispose();
    try {
      fs.unlinkSync(logFile);
    } catch (_) {
      /* still held by a process on its way out */
    }
  };
  return { client, lines, serverLog, spawns, cleanup };
}

/** Settle a promise into {value} or {error}, so a test can assert on either. */
function settle(p) {
  return p.then(
    (value) => ({ value }),
    (error) => ({ error })
  );
}

// --- framing -----------------------------------------------------------------

function testDecoderFraming() {
  const d = proto.createDecoder();
  ok(d.push('{"id":1,"ok":tr').length === 0, "decoder: a partial line yields nothing");
  const a = d.push('ue}\n{"id":2}\r\n\n{"id":3');
  ok(a.length === 2 && a[0].id === 1 && a[0].ok === true && a[1].id === 2, "decoder: the line completes, CRLF and blank lines are tolerated");
  const b = d.push("}\r");
  ok(b.length === 0, "decoder: a carriage return alone does not end a line");
  const c = d.push("\n");
  ok(c.length === 1 && c[0].id === 3, "decoder: CR and LF split across chunks still make one line");
  const bad = d.push("not json\n[1]\n");
  ok(bad.length === 2 && bad[0].id === null && /malformed JSON/.test(bad[0].error) && /non-object/.test(bad[1].error),
    "decoder: a line that is not a JSON object becomes an error message, not a throw");
}

function testDecoderIsLinear() {
  // One 24 MB line in 8 KB chunks. Appending each chunk to one string and
  // splitting all of it again copied the line about 3000 times over.
  const d = proto.createDecoder();
  const chunk = "x".repeat(8192);
  const n = 3000;
  const t0 = Date.now();
  d.push('{"id":7,"stdout":"');
  let got = 0;
  for (let i = 0; i < n; i++) got += d.push(chunk).length;
  const out = d.push('"}\n');
  const ms = Date.now() - t0;
  ok(got === 0 && out.length === 1 && out[0].id === 7 && out[0].stdout.length === n * 8192,
    "decoder: a 24 MB line arriving in 8 KB chunks decodes whole");
  ok(ms < 3000, `decoder: and in linear time (${ms} ms)`);
}

function testStreamScanner() {
  const S = display.SENTINEL;
  const frame = '{"v":1,"mime":"text/plain","encoding":"utf8","data":"hi","meta":{"id":"a"}}';
  const s = display.createStreamScanner();
  const r1 = s.push("blade> ");
  ok(r1.text === "blade> " && r1.frames.length === 0, "scanner: a prompt with no newline is not withheld");
  const r2 = s.push("x = 1\n" + S.slice(0, 5));
  ok(r2.text === "x = 1\n" && r2.frames.length === 0, "scanner: a partial sentinel is withheld");
  const r3 = s.push(S.slice(5) + frame.slice(0, 20));
  ok(r3.text === "" && r3.frames.length === 0, "scanner: a frame line in progress yields nothing");
  const r4 = s.push(frame.slice(20) + "\nblade> ");
  ok(r4.frames.length === 1 && r4.frames[0].data === "hi" && r4.text === "blade> ",
    "scanner: the frame completes and the prompt after it is emitted");
  s.push(S + "{");
  ok(s.flush() === S + "{" && s.flush() === "", "scanner: flush hands back a withheld partial line once");

  const big = display.createStreamScanner();
  const chunk = "y".repeat(8192);
  const n = 3000;
  const t0 = Date.now();
  big.push(S + '{"v":1,"mime":"text/plain","encoding":"utf8","data":"');
  for (let i = 0; i < n; i++) big.push(chunk);
  const out = big.push('","meta":{"id":"b"}}\n');
  const ms = Date.now() - t0;
  ok(out.frames.length === 1 && out.frames[0].data.length === n * 8192, "scanner: a 24 MB frame arriving in 8 KB chunks decodes whole");
  ok(ms < 3000, `scanner: and in linear time (${ms} ms)`);
}

// --- one request at a time ---------------------------------------------------

async function testTimeoutStartsAtWrite() {
  const f = fake();
  // B's 400 ms would have run out while A (600 ms) was still being answered.
  const a = settle(f.client.check("a.blade", "sleep 600 a", "fast", 5000));
  const b = settle(f.client.check("b.blade", "quick b", "fast", 400));
  const [ra, rb] = await Promise.all([a, b]);
  ok(ra.value && ra.value.echo === "sleep 600 a", "serial: the slow request is answered");
  ok(rb.value && rb.value.echo === "quick b", "serial: the one queued behind it is not timed while it waits");
  ok(f.spawns() === 1, "serial: and one process served both");
  f.cleanup();
}

async function testTimeoutFailsAlone() {
  const f = fake();
  const a = settle(f.client.check("a.blade", "sleep 3000 a", "fast", 300));
  const b = settle(f.client.check("b.blade", "quick b", "fast", 5000));
  const c = settle(f.client.eval("s", "quick c", undefined, 5000));
  const [ra, rb, rc] = await Promise.all([a, b, c]);
  ok(ra.error && /timed out after 300ms/.test(ra.error.message), "timeout: the request that outlived its timeout is rejected");
  ok(rb.value && rb.value.echo === "quick b" && rc.value && rc.value.kept === true,
    "timeout: the requests queued behind it are answered");
  ok(f.spawns() === 2, "timeout: by a second process, the first having been stopped");
  ok(f.client.available() === "yes", "timeout: the client is still available");
  ok(!f.lines.some((l) => /retrying in|giving up/.test(l)), "timeout: and it is not counted as a failure");
  // Three more in a row: a slow request never talks the client into giving up.
  for (let i = 0; i < 3; i++) await settle(f.client.check("a.blade", "sleep 3000 again", "fast", 150));
  const after = await settle(f.client.check("a.blade", "quick after", "fast", 5000));
  ok(after.value && after.value.echo === "quick after" && f.client.available() === "yes",
    "timeout: nor do several in a row");
  f.cleanup();
}

// --- the failure count -------------------------------------------------------

async function testCrashesRunOutOfRetries() {
  const f = fake();
  // Every process answers its ping and dies on the first real request.
  const r1 = await settle(f.client.check("a.blade", "crash 1", "fast"));
  ok(r1.error && /exited \(code=3\)/.test(r1.error.message), "failures: a crash rejects the request");
  const early = await settle(f.client.check("a.blade", "crash early", "fast"));
  ok(early.error && /backing off/.test(early.error.message), "failures: a request inside the backoff is refused");
  await wait(600);
  await settle(f.client.check("a.blade", "crash 2", "fast"));
  ok(f.lines.some((l) => /retrying in 2000ms \(failure 2\/3\)/.test(l)),
    "failures: the second crash is failure 2, although a ping succeeded in between");
  await wait(2100);
  await settle(f.client.check("a.blade", "crash 3", "fast"));
  ok(f.client.available() === "no" && f.lines.some((l) => /giving up/.test(l)), "failures: the third gives up");
  const dead = await settle(f.client.check("a.blade", "quick", "fast"));
  ok(dead.error && /unavailable/.test(dead.error.message) && f.spawns() === 3, "failures: and nothing more is spawned");
  f.cleanup();
}

async function testAnswerClearsTheCount() {
  const f = fake();
  await settle(f.client.check("a.blade", "crash 1", "fast"));
  await wait(600);
  const good = await settle(f.client.check("a.blade", "quick", "fast"));
  ok(good.value && good.value.echo === "quick", "failures: the respawned process answers");
  await settle(f.client.check("a.blade", "crash 2", "fast"));
  const firsts = f.lines.filter((l) => /retrying in 500ms \(failure 1\/3\)/.test(l)).length;
  ok(firsts === 2, "failures: an answered request clears the count, so the next crash is failure 1 again");
  f.cleanup();
}

// --- stream errors -----------------------------------------------------------

async function testWriteToADeadProcess() {
  const f = fake();
  await f.client.check("a.blade", "quick", "fast");
  // The server exits on the first chunk of this request; the other megabytes
  // are still in the pipe, and the write fails after write() has returned.
  const r = await settle(f.client.check("a.blade", "deaf " + "z".repeat(8 * 1024 * 1024), "fast", 5000));
  await wait(200);
  ok(!!r.error, "streams: a request to a process that died mid-write is rejected");
  ok(uncaught.length === 0, "streams: and the failed write does not reach the host as an uncaught error");
  await wait(600);
  const again = await settle(f.client.check("a.blade", "quick again", "fast"));
  ok(again.value && again.value.echo === "quick again", "streams: the client recovers");
  f.cleanup();
}

// --- dispose -----------------------------------------------------------------

async function testDispose() {
  const f = fake();
  const a = settle(f.client.check("a.blade", "sleep 2000 a", "fast"));
  const b = settle(f.client.check("b.blade", "quick b", "fast"));
  await wait(300);
  f.client.dispose();
  const next = settle(f.client.check("c.blade", "quick c", "fast"));
  const [ra, rb, rn] = await Promise.all([a, b, next]);
  ok(ra.error && /disposed/.test(ra.error.message), "dispose: the request in flight is rejected");
  ok(rb.error && /disposed/.test(rb.error.message), "dispose: so is the one still queued");
  ok(rn.value && rn.value.echo === "quick c", "dispose: a request made straight after it is answered");
  f.cleanup();

  // dispose() while the first ping is still out: the old handshake must not
  // fail the request that follows, nor stop the process started for it.
  const g = fake({ FAKE_PING_DELAY: "400" });
  const first = settle(g.client.check("a.blade", "quick first", "fast"));
  await wait(100);
  g.client.dispose();
  const second = await settle(g.client.check("a.blade", "quick second", "fast"));
  const rf = await first;
  ok(rf.error && /disposed/.test(rf.error.message), "dispose: a request waiting on the handshake is rejected");
  ok(second.value && second.value.echo === "quick second" && g.client.available() === "yes",
    "dispose: and the next one gets a process of its own");
  await wait(500);
  const third = await settle(g.client.check("a.blade", "quick third", "fast"));
  ok(third.value && g.spawns() === 2, "dispose: which the abandoned handshake does not take down");
  g.cleanup();
}

(async () => {
  testDecoderFraming();
  testDecoderIsLinear();
  testStreamScanner();
  await testTimeoutStartsAtWrite();
  await testTimeoutFailsAlone();
  await testCrashesRunOutOfRetries();
  await testAnswerClearsTheCount();
  await testWriteToADeadProcess();
  await testDispose();
  await wait(100);
  ok(uncaught.length === 0, `no uncaught error or unhandled rejection in the whole run${uncaught.length ? ": " + uncaught[0] : ""}`);
  console.log(`\n${passed} passed, ${failed} failed`);
  process.exit(failed === 0 ? 0 : 1);
})();
