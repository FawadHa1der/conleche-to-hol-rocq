# Compare vector memory before substituting the caller's frame

Derive memory preservation over an arbitrary input to the instruction
sequence. Project the state before substituting the two saved words.
Keep the 45 second diagnostic mode, all 55 report names and the
existing memory cap and reserve.


The [plan](retry-plan.json) rehashes all 1,695 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,686 verified reuses, 0 new successes,
1 direct failures and 8 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,429 files and the [origin check](check-origins.log) verified
1,686 successful compiles across 22,624 files.

The arbitrary-input argument compiled and so did stored_fields.
The application in stored_result stalled before its explicit
register projections were elaborated. The 45 second limit stopped
the single remaining direct failure. Keep the report pending.

No new kernel credit is claimed. `full_port_complete=false`.
