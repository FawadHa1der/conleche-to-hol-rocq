# Advance the cursor and prepare the arguments of intern_nstr

After the [two actual stores](../x64-rom-copy-loop-v4/README.md),
execute the eight instructions updating the heap cursor, writing
local five and preparing the three argument registers. This goal
ends at the fuel check before the call.

The [plan](retry-plan.json) rehashes all 1,571 sources and reparses
6 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,565 verified reuses, 2 new successes,
1 direct failures and 3 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,202 files and the [origin check](check-origins.log) verified
1,567 successful compiles across 20,416 files.

The 512-byte [source comparison](source-comparison.log) passed
against the pinned text. The frame and byte modules compiled. In
the generated source, assigning local five reads the cursor again
after the store and needs the original local equality.
No new kernel credit is claimed. `full_port_complete=false`.
