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

## Compiler diagnostic

The driver exited 1 with 6,052 verified reuses, 4 new successes,
1 direct failures and 7 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 12,201 files and the [origin check](check-origins.log) verified
6,056 successful compiles across 74,681 files.

The copy, span, producer and spn_pool site lemmas compiled. In
AguaLPendingTempListHandoff.ordered the flag fixed the implicit state
to the earlier entry. The actual check_value_group call has the
same heap and different locals. Supply its full state explicitly
to the existing frame lemma.
No new kernel credit is claimed. `full_port_complete=false`.
