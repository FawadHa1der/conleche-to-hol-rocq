# Use the established arena size for the copied indices

The [previous compiler timeout](../x64-rom-eq-return-v1/README.md)
was in the first stack preservation proof for the arena writes.
Move the two index comparisons to binary integers and rewrite with
the existing 2^32 length theorem. Apply the store result to the
same byte extension as the copy loop. Keep the previous statement
and original time and memory limits.

The [plan](retry-plan.json) rehashes all 1,676 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,674 verified reuses, 0 new successes,
1 direct failures and 1 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,399 files and the [origin check](check-origins.log) verified
1,674 successful compiles across 22,199 files.

The array bound and stack_copy now pass. The [second
timeout](driver.log) occurred later at the spill in entry_keeps.
The same 1,674 compiled modules are available for reuse. No new
success marker was produced.
No new kernel credit is claimed. `full_port_complete=false`.
