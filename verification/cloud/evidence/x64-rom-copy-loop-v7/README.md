# Preserve stack slots when setting argument registers

Generalize the stack-slot statement over a machine before
argsReady. Use that statement for the [specific cursor and
arguments](../x64-rom-copy-loop-v6/README.md).

The [plan](retry-plan.json) rehashes all 1,571 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,569 verified reuses, 0 new successes,
1 direct failures and 1 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,188 files and the [origin check](check-origins.log) verified
1,569 successful compiles across 20,504 files.

The slot transport now checks in the compiler trace. The following
step applying the post-store memory fact reached the 45 second
limit. One module timed out and the driver endpoint was blocked.
Keep this run as a diagnostic only.
No new kernel credit is claimed. `full_port_complete=false`.
