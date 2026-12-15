# Retry the record fields and pending destination test

This [selection](plan.json) has the same 1,040 modules and 10,459
imports as the [first run](../agua-source-pending-v2/README.md).
The changes specialize the five field positions before rewriting
the decoder and explicitly unfold the array predicate before the
Boolean test. The previous 1,029 compiler records can be considered
for reuse. All copies still require exact source and dependency hashes.
`full_port_complete=false`.
