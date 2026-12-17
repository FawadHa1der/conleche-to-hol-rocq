# Trace stores into the level pool

Two more files specialize the [list-cell selection](../agua-worker-list-cells-v1/README.md).
The proposed proof tracks the actual array-144 span through spn_pool
and its recursive calls. It treats a reached store even if a later
suffix fails. The final worker theorem keeps the six insertion
cases and the overlapping writes by the other 25 producers.

The [source check](compare.py) keeps the earlier three targets,
adds AguaLPendingTempListAfterStoreCases and compares all 6,064
module hashes and 79,993 imports. [Both plans](comparison.json)
matched. The [queries](queries.log) retain each name once in order.
Use this single request in place of the two unlaunched worker
plans. It has 12 new module checks and 6,052 potential reuses.
All compiler and kernel checks are pending.

`proof_acceptance=false`, `full_port_complete=false`.
