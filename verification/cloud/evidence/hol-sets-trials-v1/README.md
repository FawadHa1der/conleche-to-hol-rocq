# Isolated finite sets prerequisite

The [build and proof logs](diagnostics.tar.gz) record a fresh native
trial of the extracted sets.ml slice and row 111 arithmetic. The seven
named set lemmas, MAX_LE and all five arithmetic sites passed. Axioms,
basic rewrites and type constructors were unchanged.

```sh
python3 -B verification/cloud/diagnose_hol_sets.py --execute
```

The combined replay still needs the registration audit for the new
constants and definitions, including FINITE and FINREC. The arithmetic
and closure checks in this trial carry no component acceptance.
`full_port_complete=false`.
