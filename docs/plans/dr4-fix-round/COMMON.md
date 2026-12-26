# DR4 fix round, 2026-12-25: common brief (every lane reads this first)

Six builder lanes in two teams work open and part-solved cards of the Deep Review 4 page.
Team A (types and units): a1, a2, a3. Team B (storage and leaks): b1, b2, b3.
Each team has ONE Sonnet test runner. The lead is the main conversation, addressed as `main`.
Agent ids of the runners and lanes are in `/home/user/dr4/AGENTS.txt` (read it when you need one).
The card texts of the page, as shown, are in `/home/user/dr4/briefs/dr4_cards.md`.
This round runs in ONE Linux cloud container (4 cores, 15 GB) shared by all eight agents.

## Your tree

- Worktree `/home/user/dr4/<lane>`, branch `claude/dr4-fix-<lane>`, off `claude/dr4-fix-base` = master 2cc77d2b8.
- Scratch `/home/user/dr4/<lane>_s`: probes, notes, scripts. Do NOT use `/tmp/claude-0/...` (it is one
  folder for all agents; same-named scripts overwrite each other). Keep `RESUME.md` in your scratch
  (done / next / open questions), updated after each item, so that you can go on after losing context.
- Reference build of the base: `/home/user/dr4/merge/bin/Release/net10.0/Blade`. Use it to answer "is this
  on master too?" and for A/B. Never edit or build `/home/user/dr4/merge`.
- Never touch the main checkout `/home/user/Blade` (it holds another task's work), another lane's tree,
  or any other worktree. Never push. Never merge master or another lane into your branch.
- Read `CLAUDE.md` in your worktree first: it holds the rules of the compiler code (chains, the walker
  census, the three kinds of failure, knobs, nullness, 0 warnings, the lanes as differential twins).
  Its Windows notes (MSYS2, `Blade.exe`, CRLF) do not apply here: the binary is `Blade`, g++ is on PATH.

## Building

- Only through the lock script (ONE build at a time in this container: a build takes about 2.2 cores and
  4 GB): `/home/user/dr4/tools/build.sh /home/user/dr4/<lane> <lane>`
  Run it with the Bash tool, `run_in_background: true` (a build is 2 to 5 minutes and you may wait for
  the lock; a foreground command is cut at 2 minutes); you are woken when it exits. Read its last line:
  `BUILD EXIT 0`. Warnings are errors. A build time under 20 s means nothing was compiled.
- A new `.fs` file needs its `<Compile>` entry in `Blade.fsproj`, in dependency order.
- Batch your edits: build once per batch of changes, not once per line. Six lanes share the lock.

## Running programs

- `blade` = `/home/user/dr4/<lane>/bin/Release/net10.0/Blade`. Put probes in your scratch folder and run
  them there. Never run `blade run` on a file under `tests/corpus`, and never let two blade processes
  share one working folder (use one subfolder per parallel probe).
- Useful: `blade run p.blade --print-form test`, `blade check`, `blade emit p.blade -o out.cpp`,
  `blade plan p.blade`, the LLVM lane with `BLADE_LLVM=1 BLADE_LLVM_CLANG=/usr/bin/clang`, and leaks with
  `blade run p.blade --memcheck` (ASan build; read the line `BLADE-MEMCHECK: ... outstanding_blocks=`).
  Top-level bindings stay allocated by design, so a leak is shown by SCALING: the same program at 100
  and at 1000 calls.
- Keep the machine alive: at most two probe processes at once per lane, no interpreter run of a program
  with a huge static extent (one took 10 GB), prefix anything that may run long with `timeout 300`.
- There are no `blade_*` MCP tools here; `blade check` and the corpus are the language reference.

## Testing: keep it light (the owner's rule)

- You run witnesses and single programs only. You do NOT run `blade test <block>` yourself.
- Solve ALL your items first, as commits on your branch (one commit per item; incidental fixes in commits
  of their own). THEN send the whole branch to your team's runner, once:
  SendMessage to the runner's agent id:
  `JOB <lane> <sha> blocks: <key>, <key>, ... ; dirs: <corpus dir>, ...`
  Name the blocks your changes can reach (keys are in `src/CliSelfTests.fs`, `dispatchTest`; bare `blade`
  lists them), at most eight, plus every corpus directory you added a test to. Team B: include `memfree`.
  The runner builds a detached copy of that sha, runs the blocks and answers you with the totals and the
  failing tests. While it runs, end your turn with the one line `WAITING ON RUNNER`; its answer resumes
  you. Do not poll. Fix what is red; ask for a re-run of the red blocks only.
- The whole suite and the differentials run ONCE, at the end, on the merged tree. Not by you.

## Tests you add

- Conventions: `CLAUDE.md` ("Corpus test conventions") and `tests/corpus/README.md`. Pins are written
  from `--print-form test` output. Never loosen a pin to make a test pass.
- Test numbers come from YOUR band, which is free in every directory:
  a1 2100-2139, a2 2140-2179, a3 2180-2219, b1 2220-2259, b2 2260-2299, b3 2300-2339.
- Every fix gets a witness that fails on the base and passes on your build. A new refusal gets a
  `(rejects)` test with its code pinned. A leak fix: look at how `memfree/673` to `699` are judged and do
  the same (with a control that must stay allocated where the fix frees something).

## The ledger

- `bench/notes/gap-register.md`. Its lines are thousands of characters long. NEVER GNU-grep it with a
  bounded repetition or `.{0,N}` (that once took 8 GB and nearly took the box down). Read a row with
  awk: `awk '/^\| G1121 /' bench/notes/gap-register.md` (plain `grep '^| G1121 '` is fine too).
- Update the rows of YOUR items in place: append `**FIXED 2026-12-25 (dr4-fix <lane>).** what was wrong,
  the fix (function names), tests, LEFT: ...`. Say plainly what is left.
- New rows only from your range, added at the END of the table:
  a1 G1130-1139, a2 G1140-1149, a3 G1150-1159, b1 G1160-1169, b2 G1170-1179, b3 G1180-1189.
- If a fix changes a rule that `docs/formalism.md` or `docs/features.md` states, change the sentence in
  the same commit.

## Bugs you find along the way (follow this exactly)

When you meet a bug that is not your item:

1. Search the ledger for it. If it has a row, it is known: work around it, or fix it if it blocks you
   (and say so in the row).
2. If it has no row, read `/home/user/dr4/FINDINGS.md`.
   - Already there: another lane found it first and owns it. Add `<lane> saw it too` under its entry,
     send main `SEEN TOO <lane>: <title of the entry>`, and do NOT fix it. Work around it.
   - Not there: append an entry (the format is in the file), send main
     `NEW FINDING <lane>: <one sentence> | repro: <at most three lines> | fixing: yes/no`,
     and go on without waiting for an answer.
3. Fix it yourself when it is in your team's area and either small or in your way: a commit of its own,
   a row from your range, a test. Otherwise give it a row marked `open` and leave it.

Main broadcasts only when two lanes meet the same bug; a message that starts with `BROADCAST` says who
owns it.

## Decisions are the owner's

The open decisions on the page are not yours to make. If an item needs a language ruling that neither
`docs/formalism.md` nor the ledger row gives, take the conservative reading (a coded refusal, never a
silent value), write `NEEDS RULING: <question>` into the row, and put it in your final report. Do not
change a rule the docs state because it would make your item easier.

## Working beside other lanes

- Your team's other lanes edit the same large files. Keep each diff small and local: no reformatting, no
  moving of code you do not change, no renames outside your item.
- Line endings: files are LF in this checkout; keep them so (`git diff --stat` shows your lines only).
- Commit on your own branch: run `git -C /home/user/dr4/<lane> branch --show-current` in the same command
  as the commit. End commit messages with the attribution lines your instructions give, and name no
  model in them.
- Stop only processes you started, by pid. No benchmarks. No `find /`.

## The bar

- The lanes are twins: a change of behaviour lands in the interpreter, the C++ generator and the LLVM
  lane together. A leak fix covers both compiled lanes, or the row says what the LLVM lane still does.
- No silent wrong value, ever. Where you cannot make a program right, refuse it with a code.
- Do not make a right program wrong or refused. When you add a refusal or a requirement, compare
  accept / refuse against the base exe on the nearby spellings.
- Close the CLASS the row names, not only its witness: `if` / `match` / block; `let` / return / member /
  argument; top level / function body / kernel. List in the row what you leave.

## Messages

`SendMessage` may be a deferred tool: load it with ToolSearch `select:SendMessage`. To the lead:
`to: "main"`. If a send to main fails, append the message to `/home/user/dr4/INBOX.md` instead. If a send
to the runner fails, end your turn with the line `RELAY TO RUNNER: JOB ...` and the lead passes it on.
Message main only for: `NEW FINDING` / `SEEN TOO`, `BLOCKED <lane>: ...` (you cannot go on), and
`BRANCH READY`. No progress notes.

`BRANCH READY <lane> <sha>` is sent once, when the runner's job on that sha is green. It is also your
final report. For each item: what was wrong, the fix (functions), the tests, what is left. Then:
incidental fixes; the blocks the runner ran with their totals; every program whose verdict or value
changes for a user; rulings you need.
