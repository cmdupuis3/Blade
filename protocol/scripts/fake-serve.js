// A stand-in for `blade ide serve`, for scripts/client-test.js. It answers one
// request at a time, in order, exactly like the compiler: while it is busy with
// one request it reads nothing.
//
// What a request does is spelled in its `source` (or, for a command without
// one, in its `cmd`):
//
//   sleep <ms> ...   block for that long, then answer
//   crash ...        exit with code 3 without answering
//   deaf ...         exit at once, without reading the rest of the request
//   big <n> ...      answer with a payload of <n> characters on one line
//   anything else    answer at once
//
// FAKE_LOG names a file that receives one line per event, prefixed with the
// process id, so a test can count processes and see the order requests ran in.
// FAKE_PING_DELAY delays the answer to a ping by that many milliseconds.

"use strict";

const fs = require("fs");

const logPath = process.env.FAKE_LOG;
function log(line) {
  if (logPath) fs.appendFileSync(logPath, `${process.pid} ${line}\n`);
}

const slab = new Int32Array(new SharedArrayBuffer(4));
function sleep(ms) {
  Atomics.wait(slab, 0, 0, ms);
}

function send(obj) {
  fs.writeSync(1, JSON.stringify(obj) + "\n");
}

function handle(msg) {
  if (msg.cmd === "shutdown") {
    log("shutdown");
    process.exit(0);
  }
  if (msg.cmd === "ping") {
    if (process.env.FAKE_PING_DELAY) sleep(Number(process.env.FAKE_PING_DELAY));
    send({ id: msg.id, ok: true, serve: 1, version: "fake" });
    return;
  }
  const what = typeof msg.source === "string" ? msg.source : msg.cmd;
  log(`${msg.cmd} ${what.slice(0, 40)}`);
  const nap = /^sleep (\d+)/.exec(what);
  if (nap) sleep(Number(nap[1]));
  if (/^crash/.test(what)) {
    log("crash");
    process.exit(3);
  }
  const big = /^big (\d+)/.exec(what);
  if (msg.cmd === "eval") {
    send({
      id: msg.id, kept: true, exitCode: 0, lane: "interp", elapsedMs: 1,
      stdout: big ? "x".repeat(Number(big[1])) : "", stderr: "", bindings: [], diagnostics: [],
    });
    return;
  }
  send({ id: msg.id, tier: msg.tier, diagnostics: [], bindings: [], echo: what.slice(0, 40) });
}

log("spawn");
let buf = "";
process.stdin.setEncoding("utf8");
process.stdin.on("data", (chunk) => {
  // `deaf`: die on the first sight of the request, before its last byte has
  // been read. The client's write is then still in the pipe, and fails.
  if (buf === "" && /"source":"deaf/.test(chunk)) {
    log("deaf");
    process.exit(4);
  }
  buf += chunk;
  let nl;
  while ((nl = buf.indexOf("\n")) >= 0) {
    const line = buf.slice(0, nl);
    buf = buf.slice(nl + 1);
    if (line) handle(JSON.parse(line));
  }
});
process.stdin.on("end", () => {
  log("eof");
  process.exit(0);
});
