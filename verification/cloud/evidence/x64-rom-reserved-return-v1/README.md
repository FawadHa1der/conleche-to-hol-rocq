# Reserved-pins return address from the mapped driver

The [driver draft](../../../../rocq/X64DriverReservedReturn.v)
adds ToReservedReturn to mapped_list. A [source comparison](premises.log)
checks the original premises and both earlier conclusions. The new
path tracks the actual saved address through the miss and the same
choice stream, two traversal returns and the list invocation. This
supplies slot five to [resume_list](../../../../rocq/X64DriverReservedCalls.v)
from the caller. Exhaustion, errors and guarded exits remain explicit.
Successful return targets afterInternCall at offset 1,844,646.

The [planners](comparison.json) agreed on 1,742 sources and
25,676 imports. All ten prior targets remain. The [inventory](queries.json)
includes all 33 public lemmas and theorems across five new files.
Include the driver and its grouped report with the previous targets.
Replan against the repaired vector tail before compilation.

These are source drafts. No compiler, kernel or correspondence credit.
`proof_acceptance=false`, `full_port_complete=false`.
