# Restrict parameter name decoding to the reached insertions

The [worker draft](../../../../rocq/AguaLPendingParamStartResolved.v)
derives the earlier parameter table condition from Handoff, Visit and
[Reads](../../../../rocq/AguaLPendingParamStartRead.v).
The remaining premise requires a finite decoder result for a produced
name that actually reaches a successful persistent insertion. Three
producer paths remain, through name_get, rom_name and promote_n.
The draft derives the scratch flag condition from the insertion.
The original infer and whnf conclusions and other conditions remain.

Retain the [393 earlier queries](../agua-worker-list-audit-v1/README.md)
and check the new report alongside them.

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 6,224 sources and 83,963 imports.
All 6,064 candidate compiler imports match their original source rows.
The 160 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 71 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 23 roots.
`proof_acceptance=false`, `full_port_complete=false`.
