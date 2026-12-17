# Reuse the cursor value after the control-array store

Reduce the checked bound on the [cursor update](../x64-rom-copy-loop-v5/README.md)
before rewriting the value assigned to local five.

The [plan](retry-plan.json) rehashes all 1,571 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,567 verified reuses, 2 new successes,
1 direct failures and 1 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,205 files and the [origin check](check-origins.log) verified
1,569 successful compiles across 20,458 files.

The source cursor update and the physical frame compiled.
At the final-state constructor the proof of saved local slots
timed out. The continuation was blocked.
No new kernel credit is claimed. `full_port_complete=false`.
