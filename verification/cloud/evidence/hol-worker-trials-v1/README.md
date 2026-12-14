# Isolated HOL trials for the worker view

The [archive](diagnostics.tar.gz) preserves the arithmetic-only trial,
the failed isolated worker proof, and the traced and untraced repairs.
All use the previously built Hol_fast core and the pinned arithmetic
helper. The generated ML inputs and logs are in each trial directory.
The trial links only the definitions needed to exercise the selected
proofs. Its temporary registry gives no full-replay credit.

In `tmpuq5bvhzg`, all 53 arithmetic goals and the abstract range and
indexed environment proofs passed. The original
`SOURCE_INDEXED_BELOW_FIND_PUSH` reached the MESON depth limit. The
SOME case had substituted the map lookup but lost its equation. The
proof needs that equation to specialize the visibility invariant.
The new tactic explicitly retains it and names the pair witness.
The empty-view case now names its pair witness too.

Both `tmp8d3lnap7` (traced) and `tmpdp0mcxak` (untraced) reached
`ARITHMETIC_END` with 53 arithmetic goals, three abstract range,
eight indexed environment and fifteen worker proofs. [Seven selector
tests](selector-tests.log) include reconstruction of the historical
source digests and comparison of all theorem quotations. No assertion,
type or definition changed in row 75. The [full run preflight](preflight.log)
verified the 46-source selection. The accepted prefix remains 405.

Reproduce after restoring the interrupted version 2 staging directory
and the original Linux core and toolchain under the same proof root.

```sh
python3 -B verification/cloud/diagnose_hol_knot_arithmetic.py --through-worker-twins --execute
python3 -B -m unittest discover -s verification/cloud -p 'test_hol_knot*.py' -v
```
