# Keep the PUSH register update and encoded branch width

Use [v1](../x64-rom-check-a-prefix-v1/README.md) as compiler origin.
Inspect the load result before reducing the PUSH continuation that sets
RSP. Use the natural encoded width converted to Z for both branch proofs.
The [source comparison](comparison.json) verifies all declarations,
41 queries and the full plan against the incremental selection.

The [plan](retry-plan.json) rehashes all 1,822 sources and reparses
2 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 1,822 compiler results across
25,252 files. There were 1,818 matching reuses and 4 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 3,718 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [eight closed reports](coverage.json) cover 743 distinct names
in 133 files, including [all 41 new names](closed-X64AlignedCheckAAssumptions.json).
The result mapped_check_a retains the reader input, address bound,
checker bytes and separation hypotheses. It aligns 12 prologue,
three dispatch and 14 mode steps after ca_enter. The original terminal
cut still permits earlier returns inside the mapped text. The proof
reaches the check_a state after 10,957 steps on the same choice
stream. It supplies the stack and capacity-image conditions there.
The capacity, pin, presize and subsequent reader paths still need
alignment with the remaining execution.

These additions await recursive kernel checking. `full_port_complete=false`.
