# Isolate the branch flag and the byte array after the first store

The [initial attempt](../x64-rom-copy-loop-v1/README.md) timed out
on the concrete branch state and the pin-array projection. Generalize
the flag calculation and byte-array frame separately, then apply
both lemmas at the original machine states.

The [plan](retry-plan.json) rehashes all 1,565 sources and reparses
3 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,561 verified reuses, 0 new successes,
2 direct failures and 2 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,182 files and the [origin check](check-origins.log) verified
1,561 successful compiles across 20,256 files.

The local comparison and array frame lemmas passed. Both concrete
applications still reached the 45-second limit. No additional module
completed.
No new kernel credit is claimed. `full_port_complete=false`.
