# Deep review 4 fix round, 25 Dec 2026: the briefs

The round was first set up on the local Windows box and stopped before any lane changed a source
file; it was relaunched in a Linux cloud container, and the briefs here are the cloud ones.

Base: `claude/dr4-fix-base` = master `2cc77d2b8`.

## The split

Two teams of three builder lanes, one test runner each. Team A works in the type checker, team B in
lowering and the generators, so the teams do not edit the same files.

| Lane | Team | Cards |
|---|---|---|
| a1 | A, types | G1121 |
| a2 | A, types | G1119, G1080 |
| a3 | A, types and units | G1115, G949 (what is left), G1100 |
| b1 | B, storage | G1107 |
| b2 | B, storage | G829 (what is left), G964 (what is left) |
| b3 | B, storage | G981 (what is left), G1050 (what is left) |

Ledger ids for new rows: a1 G1130-1139, a2 G1140-1149, a3 G1150-1159, b1 G1160-1169, b2 G1170-1179,
b3 G1180-1189. Corpus test numbers: a1 2100-2139, a2 2140-2179, a3 2180-2219, b1 2220-2259,
b2 2260-2299, b3 2300-2339.

## The files

- `COMMON.md`: the rules every lane reads first (light testing, the runner, the ledger, bugs found along
  the way, decisions, messages).
- `lane-<lane>.md`: each lane's cards, what the ledger knows, and the class to close.
- `RUNNER.md`: the test runner's brief.
- `FINDINGS.md`: the shared list of new bugs; the first lane to enter one owns it, and the lead
  broadcasts only when a second lane meets the same one.
- `dr4_cards.md`: the eleven cards as the Deep Review 4 page showed them (version `1798227001-220e`), how
  the page's layers work, and its open decisions, which this round leaves alone.
- `build.sh`: the one-slot build lock.

## Where it runs

The briefs name the container's folders: worktrees and scratch under `/home/user/dr4`, the one-slot build
lock `build.sh`, and agent ids in `/home/user/dr4/AGENTS.txt`. To launch it elsewhere replace those; the
split, the bands and the protocol carry over as they are.
