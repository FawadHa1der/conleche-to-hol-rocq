# Distinguish the commit writes before specializing to the copy

Retry the same failed module from [v2](../x64-rom-eq-return-v2/README.md).
Prove the spill and cursor update separately for a symbolic machine
before composing with the copy and original frame. Preserve the same
bounds, return and call-site obligations.

The [plan](retry-plan.json) rehashes all 1,676 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,676 compiler results across
22,223 files. There were 1,674 matching reuses and 2 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,410 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The two new results cover the caller and the final composition.
All seven new sources now compile. The successful branch of
X64DriverRomEqSlots.mapped_eq_slots uses the original choice
stream through 245 + n + 11 ticks from the anonymous miss. It
recovers the handle in RAX, the cursor 12 in RDI and the four
saved outer values. Machine exhaustion remains a separate
outcome. The [timings](timings.log) show the caller proof
completed in 11.13 seconds after two 300-second timeouts. The
[byte check](../x64-rom-eq-return-v1/return_bytes.py) covers 52
bytes at the original return and the shared epilogue.
These additions await recursive kernel checking. `full_port_complete=false`.
