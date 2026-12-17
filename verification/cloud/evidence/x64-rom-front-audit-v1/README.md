# Combined x64 assumption queries

The [comparison](comparison.json) retains every proof and every
compiler candidate in [the staged selection](../x64-rom-install-fold-v1/README.md).
The 8 pending report-only files become one [command](../../../../rocq/X64FrontAuditAssumptions.v)
with the same [448 names](queries.json) in order. The [independent
review](../rocq-merge-reports-v1/README.md) also checks the complete plans.
Keep all 16 current targets for the recursive audit.

The plan covers 1,777 sources including 1,702 candidates
from [the previous compiler run](../x64-rom-pair-report-v8/README.md). These
still need origin verification. Compilation, closed-context log review
and recursive checking are pending.

`proof_acceptance=false`, `full_port_complete=false`.
