// Persistent `blade ide serve` client. This is a plain request/response data
// pipe: `Blade.exe ide serve` reads one JSON object per stdin line and writes
// one JSON object per stdout line, correlated by an integer "id"
// (./serveProto.js owns that framing so a protocol test can exercise it
// without owning a process). No pty, no echo, no :paste framing — cp.spawn
// straight to stdin/stdout.
//
// Two things a plain `blade repl` session does NOT need that this module does:
//   - A capability probe. Unlike `blade repl` (which has existed since before
//     the JSON IDE mode), `ide serve` may not exist on the compiler on
//     $PATH — the first check() lazily spawns the process and pings it; a
//     clean {ok:true} within PING_TIMEOUT_MS latches `available()` to "yes",
//     a spawn failure or ping timeout latches it to "no" for the rest of the
//     session (don't hammer a compiler that doesn't have the subcommand).
//   - Explicit restart-with-backoff. A REPL session dying mid-edit is
//     unrecoverable anyway (the accumulated bindings are gone). A `serve`
//     process dying is just a hiccup — it carries no state across requests
//     (Ide.fs resets its IDE side-channels per request) — so a process that
//     dies is respawned by the NEXT request, subject to a backoff floor
//     (500ms / 2s / 8s) so a crashing compiler can't be respawned on every
//     300ms keystroke. After MAX_ESTABLISHED_FAILURES consecutive failures
//     once serve has proven itself, we give up for the session exactly like
//     the initial probe. "Consecutive" means with no ANSWERED REQUEST in
//     between: a ping that succeeds on the respawned process does not clear
//     the count, or a compiler that starts fine and dies on every real
//     request would be retried for ever at the shortest backoff.
//
// ONE REQUEST AT A TIME. The compiler answers requests strictly in order, so
// this client sends the next one only when the previous one has settled, and
// keeps the rest in a queue. That is what makes a timeout mean something:
//
//   - A request's timeout starts when the request is WRITTEN to the process,
//     not when the caller made it. A 10s check queued behind a 25s eval is not
//     late, it has not started.
//   - A request that outlives its own timeout is the only one that fails. The
//     process is killed, because nothing else stops a computation in a
//     single-threaded loop, and the requests waiting behind it are sent to the
//     next process. The kill is the cancellation, not a fault: it does not
//     count towards giving up and it sets no backoff.
//
// Per-request timeouts are deliberately generous tier-dependent defaults
// (fast/full) since "full" runs monomorphization; callers may override per
// call.
//
// createClient() and its process: all of the above (spawn, ping probe, id
// correlation, timeouts, backoff, dispose) lives in ONE process's worth of
// private state per client instance. Two clients never share a process or any
// other mutable state — each is a fully self-contained closure. Callers that
// want a long-lived shared client (an editor's fast/slow check clocks) and
// callers that want their OWN process (a notebook, whose cell eval can invoke
// a multi-second g++ fallback that would otherwise stall every keystroke's
// fast-tier check) simply call createClient() the number of times they need.
// Host lifecycle wiring — singletons, subscription registration, activation —
// deliberately lives in the CONSUMER, not here.

"use strict";

const cp = require("child_process");
const proto = require("./serveProto");
const display = require("./display");

const PING_TIMEOUT_MS = 5000;
const DEFAULT_TIMEOUT_MS = { fast: 10000, full: 30000 };
const BACKOFF_MS = [500, 2000, 8000];
const MAX_ESTABLISHED_FAILURES = 3;
// How long an idle process gets to exit after dispose() asks it to. A clean
// exit takes a few milliseconds (delete the session directories, stop the GR
// worker); the budget is generous because the cost of missing it is only a
// kill that would have happened immediately before.
const DISPOSE_GRACE_MS = 2000;

/** The subcommand this client speaks. Overridable per client via `deps.args`
 *  (a test seam: a fake NDJSON server is spawned as `node fake-serve.js`). */
const DEFAULT_ARGS = ["ide", "serve"];

/**
 * Build one `ide serve` client. `dependencies` is
 * `{ findCompiler, output?, cwd?, args?, env? }`:
 *
 *   - `findCompiler()` (REQUIRED) returns the compiler path to spawn. Called
 *     at EVERY spawn, not once — so a client re-resolves after a rebuild
 *     (see ./resolveCompiler.js, whose newest-mtime rule depends on this).
 *   - `output` (optional) is `{appendLine(line)}` — where this client's log
 *     lines go. Omitted means silence.
 *   - `cwd` (optional) is the working directory to spawn the child in, as a
 *     string or a function returning one (a function is re-read per spawn,
 *     which is what lets a host track a folder that can change). Undefined
 *     inherits this process's cwd. Note the compiler ALSO chdirs per request
 *     (to the checked file's directory, or an eval's `cwd`), so this is only
 *     the initial value.
 *   - `args` (optional) replaces `["ide","serve"]` as the spawn arguments.
 *   - `env` (optional) is the child's environment, as an object or a function
 *     returning one (a function is called at EVERY spawn, the same rule
 *     `findCompiler` follows, so a host can pick up a settings change without
 *     re-creating the client). Undefined — the default, and what every caller
 *     got before this hook existed — inherits this process's environment
 *     wholesale. NOTE that an object REPLACES the environment rather than
 *     extending it (that is Node's spawn semantics, not ours): a caller adding
 *     one variable must spread the parent's, e.g.
 *     `env: () => ({ ...process.env, GRDIR: grRoot })`. The compiler needs
 *     exactly that for GR renders — `renderPlot` spawns a native worker that
 *     resolves its DLLs off `GRDIR`/`PATH`.
 *
 * `label` (optional, default "blade serve") tags this client's lines in the
 * output channel, so a second client (e.g. a notebook's dedicated process)
 * doesn't read as the same process in the log.
 *
 * Returns `{ available, check, checkCells, eval, resetSession, renderPlot,
 * dispose }` — see the matching functions below for behavior. All mutable
 * state (proc, pending requests, availability latch, backoff bookkeeping) is
 * private to the returned client.
 */
function createClient(dependencies, label) {
  const deps = dependencies;
  const tag = label || "blade serve";

  /** @type {import("child_process").ChildProcess | undefined} */
  let proc;
  let nextId = 1;
  /** The request written to the process and not yet settled, by id. Holds at
   *  most one entry of the queue below plus, during a handshake, the ping.
   *  @type {Map<number, { resolve: (msg: object) => void, reject: (err: Error) => void, isPing: boolean }>} */
  let pending = new Map();
  /** Requests accepted and not yet written, oldest first.
   *  @type {Array<{ encode: (id: number) => string, timeoutMs: number, resolve: (msg: object) => void, reject: (err: Error) => void }>} */
  let queue = [];
  /** A queued request has been written and has not settled. */
  let inFlight = false;
  /** pump() is waiting for the process to be ready. */
  let starting = false;
  /** Bumped by dispose(). Work begun before a dispose() (a handshake, a
   *  written request) must not touch the state of the client that follows it:
   *  its callbacks compare the value they started under and stand down. */
  let epoch = 0;

  // "unknown" until the first ping resolves or fails; then "yes" or "no".
  let availability = "unknown";
  // Has a ping EVER succeeded this client? Governs failure handling: the
  // very first probe latches straight to "no" on any failure (one-shot);
  // once serve has proven itself once, later failures get
  // MAX_ESTABLISHED_FAILURES backoff retries before giving up the same way.
  let established = false;
  let consecutiveFailures = 0;
  let nextSpawnAllowedAt = 0;
  // Shares one spawn+ping handshake across concurrent check()/eval() calls
  // that all land before the first probe resolves.
  let handshake = null;

  function log(line) {
    if (deps && deps.output) deps.output.appendLine(`[${tag}] ${line}`);
  }

  /** The child's working directory: `deps.cwd` as a string, or the result of
   *  calling it when it's a function (re-read per spawn). Undefined — the
   *  default — inherits this process's cwd. */
  function spawnCwd() {
    const c = deps && deps.cwd;
    if (typeof c === "function") return c() || undefined;
    return c || undefined;
  }

  /** The child's argv. `deps.args` wins when it is an array. */
  function spawnArgs() {
    return deps && Array.isArray(deps.args) ? deps.args : DEFAULT_ARGS;
  }

  /** The child's environment: `deps.env` as an object, or the result of
   *  calling it when it's a function (re-read per spawn, exactly like
   *  `findCompiler` and `cwd`). Undefined hands cp.spawn no `env` at all,
   *  which is inheritance — the pre-existing behavior, unchanged for every
   *  caller that doesn't set this. */
  function spawnEnv() {
    const e = deps && deps.env;
    if (typeof e === "function") return e() || undefined;
    return e || undefined;
  }

  // --- Failure / backoff bookkeeping ------------------------------------------

  function recordFailure(reason) {
    consecutiveFailures++;
    const giveUpAt = established ? MAX_ESTABLISHED_FAILURES : 1;
    if (consecutiveFailures >= giveUpAt) {
      availability = "no";
      log(`${reason} — giving up on 'ide serve' for this session (re-create the client to retry)`);
    } else {
      const backoff = BACKOFF_MS[Math.min(consecutiveFailures - 1, BACKOFF_MS.length - 1)];
      nextSpawnAllowedAt = Date.now() + backoff;
      log(`${reason} — retrying in ${backoff}ms (failure ${consecutiveFailures}/${giveUpAt})`);
    }
  }

  /** The process answered its ping. Deliberately does NOT clear
   *  `consecutiveFailures`: see recordAnswer. */
  function recordSuccess() {
    established = true;
    availability = "yes";
  }

  /** The process answered a real request, with a result or with a live
   *  `{"error": ...}`. Only this clears the failure count. A ping proves the
   *  process started; a compiler that starts and then dies on every request
   *  must still run out of retries. */
  function recordAnswer() {
    consecutiveFailures = 0;
  }

  // --- Process lifecycle -------------------------------------------------------

  function rejectAllPending(reason) {
    const err = new Error(`blade ide serve: ${reason}`);
    for (const [, p] of pending) p.reject(err);
    pending.clear();
  }

  /** Reject every request still waiting to be written. */
  function rejectQueued(err) {
    const waiting = queue;
    queue = [];
    for (const q of waiting) q.reject(err);
  }

  /** Kill the current process (if any) and reject everything in flight.
   *  `isFailure` runs the backoff/give-up bookkeeping; pass false for a
   *  deliberate dispose(), which is not a failure. Idempotent — a second call
   *  while already torn down is a no-op, so racing failure paths (e.g. a
   *  request timeout that kills the process right as it happens to exit on
   *  its own) can't double-count.
   *
   *  `graceMs` > 0 DEFERS the kill: the process has just been asked to shut
   *  down and is given that long to do it itself. Only a clean exit runs the
   *  compiler's own cleanup (each eval session owns a temp directory, and a
   *  killed process leaves every one of them behind), so a kill is the
   *  fallback, not the method. This client is detached from the process
   *  either way -- the next request spawns a fresh one immediately. */
  function teardown(reason, isFailure, graceMs) {
    if (!proc) return;
    const p = proc;
    proc = undefined;
    p.removeAllListeners();
    if (p.stdout) p.stdout.removeAllListeners();
    if (p.stderr) p.stderr.removeAllListeners();
    if (p.stdin) p.stdin.removeAllListeners();
    // Late errors on the process and its streams are swallowed on EVERY path,
    // not only the graceful one: a write that was still buffered when the
    // process was killed surfaces as EPIPE on stdin a tick later, nothing is
    // listening any more, and an unhandled 'error' event would take the HOST
    // down.
    const swallow = () => {};
    p.on("error", swallow);
    for (const s of [p.stdin, p.stdout, p.stderr]) if (s) s.on("error", swallow);
    const alive = () => p.exitCode === null && p.signalCode === null;
    const kill = () => {
      if (!alive()) return;
      try {
        p.kill();
      } catch (_) {
        /* already gone */
      }
    };
    if (alive() && graceMs > 0) {
      // The streams keep flowing so a full pipe cannot stall the exit.
      if (p.stdout) p.stdout.resume();
      if (p.stderr) p.stderr.resume();
      // unref: a host that is itself exiting must not be held open by this.
      // The process then sees EOF on stdin, which is a clean shutdown too.
      const timer = setTimeout(kill, graceMs);
      if (typeof timer.unref === "function") timer.unref();
      p.once("exit", () => clearTimeout(timer));
    } else {
      kill();
    }
    rejectAllPending(reason);
    if (isFailure) recordFailure(reason);
  }

  function handleStdout(decoder, chunk) {
    const messages = decoder.push(chunk);
    for (const msg of messages) {
      // Out-of-band events are NOT responses. A line carrying "event" never
      // settles a pending request, even when it echoes that request's id —
      // otherwise a mid-eval display frame would resolve the eval early with
      // a payload that has no stdout/bindings (docs/display-frames.md).
      if (display.isEvent(msg)) {
        handleEvent(msg);
        continue;
      }
      const id = msg.id;
      if (id === undefined || id === null) {
        if (msg.error) log(`serve error (no id): ${msg.error}`);
        continue;
      }
      const p = pending.get(id);
      if (!p) continue; // already timed out, or an id we never sent — drop
      pending.delete(id);
      if (!p.isPing) recordAnswer();
      if (msg.error) {
        // Tag distinctly from a transport failure (timeout/spawn/crash): the
        // process answered LIVE with "I don't understand this request" —
        // e.g. an old compiler that predates eval/resetSession/surface.
        // Callers that care use this to stop retrying a command the compiler
        // will never support, without over-reacting to it (this is NOT
        // routed through recordFailure/teardown — the process is fine).
        const err = new Error(msg.error);
        err.protocolError = true;
        p.reject(err);
      } else p.resolve(msg);
    }
  }

  /** Streamed display frames (a long eval emitting plots as it goes). An
   *  unknown event kind is logged and dropped — never an error, so a newer
   *  compiler's events can't break an older client. */
  function handleEvent(msg) {
    if (msg.event !== "display") {
      log(`ignoring unknown event "${msg.event}"`);
      return;
    }
    const res = display.frameFromEvent(msg);
    if (res.ok) display.publish(res.frame, tag);
    else log(res.reason);
  }

  function handleStderr(chunk) {
    // Free-form compiler logging — never parsed, just surfaced.
    const text = String(chunk).trimEnd();
    if (text) log(text);
  }

  /** Spawn the child and wire it up. Per-process closures (rather than
   *  reading the outer `proc`/decoder from the listeners) so a stray event
   *  from an already-torn-down process can never be mistaken for the current
   *  one. */
  function spawnProcess() {
    const exe = deps.findCompiler();
    const child = cp.spawn(exe, spawnArgs(), {
      cwd: spawnCwd(),
      env: spawnEnv(),
      windowsHide: true,
    });
    const decoder = proto.createDecoder();
    proc = child;
    child.stdout.setEncoding("utf8");
    child.stderr.setEncoding("utf8");
    // A write to a process that has just died does not throw: the failure
    // arrives later as an 'error' event on stdin (EPIPE), and an 'error' event
    // nobody listens for is an uncaught exception in the host. Treat it like
    // the exit it announces.
    child.stdin.on("error", (e) => {
      if (proc !== child) return;
      teardown(`could not write to 'ide serve': ${e.message}`, true);
    });
    const ignore = () => {};
    child.stdout.on("error", ignore);
    child.stderr.on("error", ignore);
    child.stdout.on("data", (chunk) => {
      if (proc !== child) return;
      handleStdout(decoder, chunk);
    });
    child.stderr.on("data", (chunk) => {
      if (proc !== child) return;
      handleStderr(chunk);
    });
    child.on("error", (e) => {
      if (proc !== child) return;
      teardown(`could not run '${exe} ide serve': ${e.message}`, true);
    });
    child.on("exit", (code, signal) => {
      if (proc !== child) return;
      teardown(`blade ide serve exited (code=${code}${signal ? `, signal=${signal}` : ""})`, true);
    });
  }

  /** Write one request to the current process, tracked by id, rejecting on
   *  `timeoutMs` counted from this write.
   *
   *  A timeout or a failed write tears the process down (see teardown). A
   *  failed write, and the ping's timeout, are FAILURES: the process is broken
   *  or never came up. A real request's timeout is not (`isPing` false): the
   *  process is healthy and busy, and killing it is how the request is
   *  cancelled.
   *
   *  An explicit `{"error": "..."}` response, by contrast, means the process
   *  is alive and answering correctly — that just rejects THIS request. */
  function writeRequest(encode, timeoutMs, isPing) {
    return new Promise((resolve, reject) => {
      const id = nextId++;
      let settled = false;
      const timer = setTimeout(() => {
        if (settled) return;
        settled = true;
        pending.delete(id);
        const reason = `request ${id} timed out after ${timeoutMs}ms`;
        reject(new Error(`blade ide serve: ${reason}`));
        if (!isPing) log(`${reason} — stopping the process; the next request starts a new one`);
        teardown(reason, isPing);
      }, timeoutMs);
      pending.set(id, {
        isPing,
        resolve: (msg) => {
          if (settled) return;
          settled = true;
          clearTimeout(timer);
          resolve(msg);
        },
        reject: (err) => {
          if (settled) return;
          settled = true;
          clearTimeout(timer);
          reject(err);
        },
      });
      try {
        if (!proc) throw new Error("no active process");
        proc.stdin.write(encode(id));
      } catch (e) {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        pending.delete(id);
        reject(new Error(`blade ide serve: could not write request: ${e.message}`));
        teardown(`could not write request: ${e.message}`, true);
      }
    });
  }

  /** Accept one request. It is written when every request accepted before it
   *  has settled (see the module header), and its timeout runs from then. */
  function sendRequest(encode, timeoutMs) {
    return new Promise((resolve, reject) => {
      queue.push({ encode, timeoutMs, resolve, reject });
      pump();
    });
  }

  /** Write the next queued request if nothing is in flight, bringing the
   *  process up first when there is none.
   *
   *  A process that cannot be brought up (unavailable, backing off, a failed
   *  handshake) fails EVERYTHING waiting, with that reason: each of those
   *  callers would have got the same answer had it asked on its own, and a
   *  request left in the queue with nothing to send it would never settle. */
  function pump() {
    if (inFlight || starting || queue.length === 0) return;
    starting = true;
    const mine = epoch;
    ensureReady().then(
      () => {
        if (mine !== epoch) return;
        starting = false;
        if (inFlight || queue.length === 0) return;
        if (!proc) {
          // Ready a moment ago and gone again (it exited between the ping and
          // now). teardown() has recorded that; ask again, which either
          // respawns or reports the backoff.
          pump();
          return;
        }
        const next = queue.shift();
        inFlight = true;
        const done = () => {
          if (mine !== epoch) return;
          inFlight = false;
          pump();
        };
        writeRequest(next.encode, next.timeoutMs, false).then(
          (msg) => {
            next.resolve(msg);
            done();
          },
          (err) => {
            next.reject(err);
            done();
          }
        );
      },
      (err) => {
        if (mine !== epoch) return;
        starting = false;
        rejectQueued(err);
      }
    );
  }

  /** Spawn (if needed) and ping-probe the process, sharing one attempt across
   *  concurrent callers. */
  function doHandshake() {
    return (async () => {
      try {
        spawnProcess();
      } catch (e) {
        recordFailure(`could not start 'ide serve': ${e.message}`);
        throw new Error("blade ide serve unavailable");
      }
      // The process THIS handshake started. A dispose() while the ping is out
      // detaches it and lets the next request start another; whatever this
      // handshake then learns is about a process the client no longer owns,
      // and must neither kill its successor nor be counted against it.
      const mine = proc;
      let msg;
      try {
        msg = await writeRequest((id) => proto.encodePing(id), PING_TIMEOUT_MS, true);
      } catch (e) {
        // A timeout or write failure already ran teardown()+recordFailure()
        // above; an explicit {error} response from a live process has not,
        // so cover that one remaining case here without double-counting.
        if (proc && proc === mine) teardown(`ping error: ${e.message}`, true);
        throw new Error("blade ide serve unavailable");
      }
      if (proc !== mine) throw new Error("blade ide serve unavailable");
      if (!msg || msg.ok !== true) {
        teardown("ping response missing ok:true", true);
        throw new Error("blade ide serve unavailable");
      }
      recordSuccess();
      log(`available — serve=${msg.serve}, version=${msg.version || "unknown"}`);
    })();
  }

  function ensureReady() {
    if (proc && availability === "yes") return Promise.resolve();
    if (availability === "no") return Promise.reject(new Error("blade ide serve unavailable"));
    if (handshake) return handshake;
    const now = Date.now();
    if (now < nextSpawnAllowedAt) {
      return Promise.reject(
        new Error(`blade ide serve: backing off for ${nextSpawnAllowedAt - now}ms`)
      );
    }
    const p = doHandshake();
    handshake = p;
    // This derived promise exists only to clear `handshake` once p settles.
    // `p` itself is returned below and is what every real caller awaits/
    // catches (check/eval/resetSession) — but a `.finally()`'s OWN derived
    // promise re-rejects when p rejects, and nothing else references it, so
    // without this trailing `.catch()` a failed handshake becomes an
    // unhandled rejection (harmless-ish in an extension host, fatal under
    // plain Node).
    p.finally(() => {
      if (handshake === p) handshake = null;
    }).catch(() => {});
    return p;
  }

  // --- Public surface (this client) -------------------------------------------

  /** Tri-state capability: "unknown" (never probed), "yes", "no" (latched —
   *  see the module header). Synchronous — reflects the LAST probe/request
   *  outcome, does not itself trigger one. */
  function available() {
    return availability;
  }

  /**
   * Check `source` (the live buffer text, not necessarily saved) at `tier`.
   * Lazily spawns and pings on first use. Resolves with the response payload
   * object (diagnostics/bindings/providers/deduced/calls/kernels, "id", and
   * "tier" echoed back — plus "concreteType" entries on "full" responses) or
   * rejects with an Error whose message explains why (unavailable, backing
   * off, timed out, or a protocol-level `{"error": "..."}` response).
   * @param {string} fileName absolute path (resolved provider-relative paths
   *   are the compiler's job — it chdirs to this file's directory per
   *   request)
   * @param {string} source full buffer text
   * @param {"fast"|"full"} tier
   * @param {number} [timeoutMs] default 10s (fast) / 30s (full)
   */
  function check(fileName, source, tier, timeoutMs) {
    const t = tier === "full" ? "full" : "fast";
    const ms = timeoutMs || DEFAULT_TIMEOUT_MS[t];
    return sendRequest((id) => proto.encodeCheck(id, t, fileName, source), ms);
  }

  /**
   * Check a whole notebook at `tier`: `cells` is the ordered source text of
   * every CODE cell, and the COMPILER assembles them into one session source
   * (rebind-in-place, bare-expression wrapping — ReplSession.assembleCells)
   * before checking it. Stateless, exactly like check(): the entire notebook
   * travels in the request, nothing is remembered between them.
   *
   * Resolves with a normal check payload PLUS `windows` — one
   * `{startLine, endLine[, wrapLine, wrapCol]}` per input cell, in input
   * order, naming where that cell's text landed in the assembled source.
   * Rejects like eval(): `err.protocolError === true` means the process
   * answered LIVE but doesn't know "checkCells" (a compiler predating
   * notebook checking); anything else is a transport failure.
   * @param {string} fileName absolute path the compiler chdirs to the
   *   directory of, same role as check()'s
   * @param {string[]} cells code-cell sources in notebook order
   * @param {"fast"|"full"} tier
   * @param {number} [timeoutMs] default 10s (fast) / 30s (full)
   */
  function checkCells(fileName, cells, tier, timeoutMs) {
    const t = tier === "full" ? "full" : "fast";
    const ms = timeoutMs || DEFAULT_TIMEOUT_MS[t];
    return sendRequest((id) => proto.encodeCheckCells(id, t, fileName, cells), ms);
  }

  /**
   * Evaluate `source` as the next submission in REPL session `session`
   * (created on first use; append or rebind-in-place by top-level name —
   * same semantics as one `blade repl` submission). Lazily spawns and pings
   * on first use, exactly like check(). Resolves with the eval response
   * payload (`kept`, `exitCode`, `lane`, `elapsedMs`, `stdout`, `stderr`,
   * `bindings`, `diagnostics`) or rejects with an Error — `err.protocolError
   * === true` means the process answered LIVE but doesn't understand "eval"
   * (a compiler built before notebook support); any other rejection is a
   * transport failure (unavailable, backing off, timed out).
   * @param {string} session session key
   * @param {string} source the cell's source text
   * @param {string} [cwd] absolute directory relative data paths resolve
   *   against (the notebook file's directory); omitted for untitled
   *   notebooks
   * @param {number} [timeoutMs] default 30s — eval may fall back to g++;
   *   callers evaluating notebook cells should pass a generous override
   * @param {string} [cell] the label the notebook shows for this cell; a
   *   later diagnostic about it names the cell so and echoes the label in
   *   its `related` entries
   */
  function evalCode(session, source, cwd, timeoutMs, cell) {
    const ms = timeoutMs || DEFAULT_TIMEOUT_MS.full;
    return sendRequest((id) => proto.encodeEval(id, session, source, cwd, cell), ms);
  }

  /**
   * Discard session `session`'s accumulated bindings server-side (Restart
   * Kernel). Resolves with `{ok:true}` or rejects exactly like eval() —
   * `err.protocolError === true` for "unsupported command" on an old
   * compiler.
   * @param {string} session session key
   * @param {number} [timeoutMs] default 10s — resetSession does no
   *   re-lowering, so this should be near-instant
   */
  function resetSession(session, timeoutMs) {
    const ms = timeoutMs || DEFAULT_TIMEOUT_MS.fast;
    return sendRequest((id) => proto.encodeResetSession(id, session), ms);
  }

  /**
   * Re-render a figure the caller already has as a static image, through the
   * compiler's GR worker. Post-hoc: `args.spec` is the retained figure JSON
   * (`{data, layout}`), nothing re-runs, and the program need not still exist.
   *
   * Resolves with `{id, frame}` — a complete display frame (`image/png` by
   * default, base64) that can go straight through this package's
   * `display.decodeFrame` / `display.publish`. `args.plotId` is echoed into
   * `frame.meta.id`, which is what makes a panel merge the render into the
   * plot it came from rather than appending a new one.
   *
   * Rejects like eval(): `err.protocolError === true` means the process
   * answered LIVE but doesn't know "renderPlot" (a compiler predating GR
   * support — keep the toggle disabled), and that is also how a caller learns
   * GR itself is missing, since an unavailable helper or unset GRDIR comes
   * back as a live `{"error": ...}` naming the reason.
   *
   * @param {{spec: object, plotId?: string, width?: number, height?: number,
   *          format?: "png"|"svg"|"pdf"}} args
   * @param {{timeoutMs?: number}} [opts] default 30s — the worker's first
   *   render pays GR's ~2.6s cold start, later ones are tens of ms
   */
  function renderPlot(args, opts) {
    const ms = (opts && opts.timeoutMs) || DEFAULT_TIMEOUT_MS.full;
    return sendRequest((id) => proto.encodeRenderPlot(id, args), ms);
  }

  /**
   * THE RENDER FAST PATH: recompute an evaluated session under a new camera
   * without re-running it (see serveProto.encodeRender). `bindings` are the
   * camera binding names the figure's layout declared; `values` are the new
   * numbers, positionally.
   *
   * Resolves with `{id, ok, cached, frames, unchanged, elapsedMs, exitCode,
   * stderr}`. `cached:true` is the steady state and means the executable was
   * reused -- the whole reason this command exists. The frames themselves
   * arrive on the display bus as live events, not in the response: `frames`
   * counts the ones sent (bytes moved since the previous render), `unchanged`
   * the ones suppressed.
   *
   * Rejects like eval(): `err.protocolError === true` means the process
   * answered LIVE but predates this command, and the caller should fall back
   * to re-running the camera cell.
   *
   * @param {string} session
   * @param {string[]} bindings
   * @param {number[]} values
   * @param {string} [cwd]
   * @param {{timeoutMs?: number}} [opts] default the full tier's -- the FIRST
   *   call compiles, every one after is a re-run
   */
  function render(session, bindings, values, cwd, opts) {
    const ms = (opts && opts.timeoutMs) || DEFAULT_TIMEOUT_MS.full;
    return sendRequest((id) => proto.encodeRender(id, session, bindings, values, cwd), ms);
  }
  /** Tear down the current process and reset ALL state so the next
   *  check()/eval() re-probes from scratch. Safe to call when nothing is
   *  running.
   *
   *  An IDLE process (nothing in flight) is asked to shut down and given
   *  DISPOSE_GRACE_MS to exit by itself, because only a clean exit removes
   *  the temp directory each of its eval sessions owns; it is killed if it
   *  has not gone by then.
   *
   *  A BUSY process is killed at once, and every request, written or still
   *  queued, is rejected. That is this client's "kill and
   *  restart" primitive — an interrupt handler calls dispose() to stop a
   *  stuck g++ eval, and a single-threaded compiler loop in the middle of a
   *  request would not read the shutdown line anyway. Its session
   *  directories are left behind; the compiler sweeps those of dead
   *  processes the next time `ide serve` starts. */
  function dispose() {
    const idle = pending.size === 0 && queue.length === 0;
    if (proc) {
      try {
        proc.stdin.write(proto.encodeShutdown());
        if (idle) proc.stdin.end();
      } catch (_) {
        /* pipe already gone — the kill() in teardown() below covers it */
      }
    }
    teardown("blade ide serve disposed", false, idle ? DISPOSE_GRACE_MS : 0);
    rejectQueued(new Error("blade ide serve: blade ide serve disposed"));
    epoch++;
    inFlight = false;
    starting = false;
    availability = "unknown";
    established = false;
    consecutiveFailures = 0;
    nextSpawnAllowedAt = 0;
    handshake = null;
  }

  return { available, check, checkCells, eval: evalCode, render, resetSession, renderPlot, dispose };
}

module.exports = { createClient };
