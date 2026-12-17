# Derive the initial worker sort memo table

[The visit lemma](../../../../rocq/AguaLPendingMemoStartVisit.v)
derives the memo sort condition from the handoff and visit.
[The combined draft](../../../../rocq/AguaLPendingMemoStartResolved.v)
keeps the infer and whnf conclusions of the [scratch write selection](../agua-worker-scratch-writes-v1/README.md).
The other graph, name, ordering, parameter and temporary rule
conditions remain. The report adds all public lemmas, including
helpers that the original scratch queries omitted.

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 6,216 sources and 83,699 imports.
All 6,064 candidate compiler imports match their original source rows.
The 152 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 32 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 25 roots.
`proof_acceptance=false`, `full_port_complete=false`.
