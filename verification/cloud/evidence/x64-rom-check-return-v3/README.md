# Check the abstract pin-loop proof in the full return selection

Compile the exact [focused edit](../x64-rom-check-argument-focus-v1/README.md) with
the original ROM. Import the inline function chunk and front execution
definitions where referenced. Give the reader memory equalities their
intermediate state explicitly and keep distinct names for the cap bytes
and the entry state. See [the earlier diagnostic](../x64-rom-check-return-v2/README.md).
No added premises or changed statements.

The [plan](retry-plan.json) rehashes all 1,787 sources and reparses
7 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,763 verified reuses, 5 new successes,
2 direct failures and 17 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,651 files and the [origin check](check-origins.log) verified
1,768 successful compiles across 23,938 files.

The five new successes include the [abstract pin argument](../x64-rom-check-argument-focus-v1/README.md)
in the normal build. The reserved caller left a word argument unapplied.
The vector proof reached the 300-second limit converting a nested memory
write. A [focused edit](../x64-rom-check-vector-focus-v1/README.md) compiled in 3.66 seconds.

No new kernel credit is claimed. `full_port_complete=false`.
