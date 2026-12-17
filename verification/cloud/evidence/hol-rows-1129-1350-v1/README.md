# Split and cached installer replay preparation

The [driver](../../hol_knot_split_schedule.py) and the
[separate reviewer](review.py) agree on all [25 source fields](compare.log).
These include the plan, observer, continuation and both sets of source
digests. The [43 driver and regression tests](runner-tests.log) and
[12 reviewer tests](tests.log) use source checks and fixtures only.

Rows 1129–1350 add 222 original modules. The planned 114 commands cover
225 units with 780 exported theorems, 187 ordinary declarations,
two witnesses for one datatype and nine for the three relations.
The five uses of recursive cases in proofs at rows 1308, 1314 and 1349
are restricted to the outer occurrence. Three uses of the unbound
ML name `MAP_MAP` at 1341 and 1342 use `GSYM MAP_o` from the pinned
HOL Light lists library. [The staging code](../../hol_split_tactics.py)
retains every original quotation and [the independent checks](split_review.py)
recover the original bytes. No source theorem is removed.

Both the driver and reviewer still require the checked result and
the independent review through row 1128. The previous segment must
include all four delayed rows before these commands can run.

`proof_acceptance=false`, `full_port_complete=false`.
