# Transport the counter through the release and argument moves separately

Keep the decrement out of the conversion. Compare registers on the
two sides of the stack release and the argument moves separately.
Use the existing unsigned arithmetic theorem on the actual intermediate
state. The ROM trace, exhaustion branch, store and postcondition are unchanged.

The [plan](retry-plan.json) rehashes all 1,702 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,691 verified reuses, 0 new successes,
1 direct failures and 10 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,442 files and the [origin check](check-origins.log) verified
1,691 successful compiles across 22,750 files.

The two rewrite tactics and reflexivity finish in the R14
release helper, but checking the resulting term reaches the
45-second limit. Ten dependent modules remain blocked.
No new kernel credit is claimed. `full_port_complete=false`.
