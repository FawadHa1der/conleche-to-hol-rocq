# First least relation after the stored LFP data

The [source preview](preview.json) covers 148 unchanged sources,
453 exports, 47 ordinary declarations, one inductive relation and
three auxiliary witnesses. The [first source](first.json) isolates
source_fueledRun. Its definition, rules, induction and cases are
checked against the typed relation and original quotation. Retain
the relation registration and ordinary declarations separately
in the audit. Require both counts to agree with the full kernel
delta and include the relation exactly once in both output totals.

The [driver](../../hol_knot_irun.py) compares each earlier observation
with the replay through row 567 before checking new events. It
uses the existing source and inductive checkers and the serial
command runner with parallel input hashing. The [monitor](../../hol_irun_exit.py)
uses the frozen exit protocol. The [40 tests](tests.log) cover
selection, command layout, staging, stream boundaries, typed
witness checks, registration counts and reconstruction.

Reproduce from verification/cloud.

```sh
python3 -B hol_knot_irun.py --last 568
python3 -B hol_knot_irun.py
python3 -B -m unittest -v test_hol_knot_irun test_hol_knot_inductive test_hol_knot_lfp test_hol_knot_lfp_segment test_hol_parallel_hashes
```

Execution and reconstruction are disabled until the completed
predecessor and independent review supply RESULT567 and REV567.
These previews establish no new mathematical replay.
`proof_acceptance=false`, `full_port_complete=false`.
