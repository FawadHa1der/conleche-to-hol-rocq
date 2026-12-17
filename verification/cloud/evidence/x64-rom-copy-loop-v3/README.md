# Check both conditional instructions independently of the store

In the [prior pass](../x64-rom-copy-loop-v2/README.md) the general
flag result passed but applying the branch at a concrete state timed
out. Factor the complete test and branch over arbitrary register
contents. Transport the two byte observations along explicit array
equalities, separately from the large memory expressions.

The [plan](retry-plan.json) rehashes all 1,565 sources and reparses
3 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,561 verified reuses, 1 new successes,
1 direct failures and 2 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,184 files and the [origin check](check-origins.log) verified
1,562 successful compiles across 20,271 files.

The complete byte read proof compiled. The branch now checks
through the first store. In the loop tail the comparison rewrite
did not find its expected flag expression.
No new kernel credit is claimed. `full_port_complete=false`.
