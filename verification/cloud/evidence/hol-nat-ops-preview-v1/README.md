# Polymorphic natural operations in row 287

The [source preview](preview.py) starts from the row 197 result digest
and the [projected registration plan through row 286](../hol-post-handoff-v1/independent-preview.json).
It checks dependencies, source bindings and the observer for 69 more
sources through row 355. The [selection](preview.json) covers
294 exports and 26 direct definitions. Reproduce it from the checkout
with `python3 -B verification/cloud/evidence/hol-nat-ops-preview-v1/preview.py`.

The [observer](../../hol_knot_nat_ops.py) checks the two original
equations in [source_nat_recurrence.ml](../../../../hol-light/source_nat_recurrence.ml).
It requires four distinct generated type variables for source_natOp1
and three for source_natOp2. The parsed declaration must match the
registered constant scheme by a reversible, disjoint renaming.
The independent decoder rebuilds each right-hand side from the
arguments of the left-hand side, including the call of source_natOp1
inside source_natOp2. The ordinary declaration, closed-term and registry
checks still apply.

The [26 tests](tests.log) include a changed body on both sides of
a simulated transcript, partial type overlap, wrong substitutions,
specialization and altered source quotations. For a future row 287
execution, bind the observer, retain its raw parse records, check
abbreviations before verifying the two maps and pass the ordinary
rows to the full audit. No initializer was executed by this preview.

`proof_acceptance=false`, `full_port_complete=false`.
