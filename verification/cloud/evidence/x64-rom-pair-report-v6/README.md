# Move the R14 transport below unsigned conversion

Keep the released register equation separate. Rewrite it before
applying the fuel lemma on the original state, so conversion does
not expand the 64-bit projections over the complete released frame.
The exhaustion case and all statements remain unchanged.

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

The new helper localized the 45-second timeout to direct conversion
between the released register and the counter in the original burned
state. The tail statement was unchanged. The ten dependent files,
including both reports, remain blocked.
No new kernel credit is claimed. `full_port_complete=false`.
