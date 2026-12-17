# Plan new targets from a pinned source graph

The [measurement](measure.jsonl) used the 108-target kernel request
as a source index. Adding the worker and reader roots selected 7,155
modules, including 38 new sources. Every selected file was hashed.
The independent full planner produced identical plan and pin files.
The reader-only selection also reproduced its archived delta exactly.

| Source selection | Imports | Full parse | Pinned plan with new targets |
| --- | ---: | ---: | ---: |
| Worker and reader with prior audit | 97,336 | 9.098 s | 0.533 s |
| Reader only | 22,764 | 5.030 s | 0.284 s |

These are single-run planning times. The [comparison](compare.py)
includes indexing and JSON encoding in both timings. Run it from this
checkout with the external generated sources present. The [97 tests](tests.log)
include stale pins, target changes, cycles, conflicting files, changed
imports and recovery of both plan files.

Use `rocq_fixed_retry.py --target NAME` once per root, in order, with
the same path and digest arguments as for a fixed retry. Pass
`--changed NAME` for each selected edit to an existing module.
Without explicit targets the fixed graph rules still apply. The
pinned prior plan must use the same parser semantics. No compiler
object is read by the planner. The driver still checks all pins, both
coqdep reports and compiler records before the recursive audit.

`proof_acceptance=false`, `full_port_complete=false`.
