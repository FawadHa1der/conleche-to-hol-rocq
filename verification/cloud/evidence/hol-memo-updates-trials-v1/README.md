# Row 88 cache update proofs

The [two trials](diagnostics.tar.gz) checked all six original statements
against the archived plan. Two proofs run in the isolated context.
The four body proofs need the full structural development. The
[review](review.json) checked all four command receipts, the output and
evidence digests, and the two trial script snapshots.

Both trials use the six existing backing proofs directly for unchanged
fields, case-splitting the queried key before introducing the lookup
assumption. Trial 1 proved the unary update. A binary key equality then
took 3,134,386 reported inferences for one case. The 120-second wall
limit stopped the next search. Trial 2 splits that pair equality and
substitutes its components and the boolean result directly. The other
branch reuses the old backing theorem. Both closed propositions passed
in 24.93 seconds, including HOL startup.

The current translation reverses the proof edits to recover the original
source hash. The generated diagnostic ML matches trial 2 byte for byte
after accounting for the binary trace moving from line 26 to line 31.
Seven knot planner tests passed. The initial receipt inspection expected
an outputs field on the timed-out run. The corrected inspection checked
the declared outputs of both compilers and every evidence digest.

```sh
python3 -B verification/cloud/diagnose_hol_memo_updates.py --trace --repair --execute
python3 -B -m unittest discover -s verification/cloud -p 'test_hol_knot*.py'
```

The mathematical prefix remains 405. The combined proof and registration
checks are still required. `full_port_complete=false`.
