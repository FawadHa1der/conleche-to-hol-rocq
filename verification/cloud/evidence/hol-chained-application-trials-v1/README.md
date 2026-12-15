# Application, binder and cached-loop diagnostics

These isolated HOL Light runs check exact statements, generated type
variable renaming, absence of hypotheses and free variables, and the
order of the trace. The three cases share prerequisites. Counts must
not be added to the accepted prefix of 405 sources. The combined replay
and the registration audit for rows 65–110 remain pending.

| Trial | Completed / planned | Seconds | Outcome |
| --- | ---: | ---: | --- |
| application | 108/108 | 85.90 | Passed |
| binder | 98/103 | 21.58 | Stopped at `SOURCE_KNOT_LAM_CHAINED_RUN` |
| cached | 116/137 | 120.04 | Time limit at `SOURCE_CACHED_INFER_RUN_LOCAL` |
| app2 | 108/108 | 21.78 | Passed |
| binder2 | 101/103 | 23.58 | Stopped at `SOURCE_BULK_LAMS_ORIGINAL_LEAF_RUN` |
| cached2 | 122/137 | 25.63 | Stopped at `SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS` |
| binder3 | 102/103 | 120.09 | Time limit at `SOURCE_BULK_PIS_ORIGINAL_LEAF_RUN` |
| cached3 | 131/137 | 32.54 | Stopped at `SOURCE_BULK_LAMS_STEP_JOIN` |
| cached4 | 135/137 | 23.28 | Stopped at `SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS` |
| binder4 | 103/103 | 22.59 | Passed |
| cached5 | 137/137 | 23.25 | Passed |

The [review](review.json) covers the 22 actual compiler and runtime
receipts, 35,031 input hash checks, 55 compiler outputs and the terminal
results. The [trial archive](trials.tar.gz) includes failed searches,
the seven driver versions, selected historical sources and the exact
generated ML. After restoring the toolchain, core and knot v2 under
`/workspace/.proof-native`, extract the archive under that same root on a
clean machine. Run `python3 -B check_trials.py | cmp - review.json` here
to recheck the receipts. The compiler and runtime inputs must be available.

## Changes

* The application induction now extracts the recursive fuel and middle
  application directly. The first passing trial took 85.90 seconds.
  Direct witness construction reduced that run to 21.78 seconds.
* The lambda and Pi proofs keep the original success equations when
  decomposing a recursive result. The induction hypotheses are instantiated
  at the observed next stack, expression, context and fuel.
* The cached proofs instantiate the call simulation at the concrete state
  and result. They expose the leaf and step witnesses, then specialize the
  induction hypotheses to the observed cached calls.

All twelve changed proof bodies preserve the original statements. The
inverse edits in [the selector](../../hol_knot_sources.py) reconstruct
the historical sources byte for byte. The final traced scripts for all
three cases match the successful trials. Dry preparation is available
from the checkout root.

```sh
for case in application binder cached; do
  python3 -B verification/cloud/diagnose_hol_chained.py --case "$case" --repair --trace
done
```

Use `--execute` only for a new bounded diagnostic with the proof slot free.
No diagnostic establishes correspondence or completion.
`full_port_complete=false`.
