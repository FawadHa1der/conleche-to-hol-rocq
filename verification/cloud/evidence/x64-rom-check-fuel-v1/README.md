# Compare the source fuel and full checker reply

The [comparison](../../../../rocq/X64DriverCheckAComparison.v) relates
the mapped [check_a path](../x64-rom-check-mapped-v1/README.md) to an
actual bounded numeric execution from ca_start with CheckerReturn
and DriverOutcome. It quantifies the two choice streams independently.
It does not assert that the traces coincide.

[Fuel monotonicity](../../../../rocq/AguaLRunFuelRef.v) accounts for
four extra levels of source interpreter depth in checkOriginal.
[Agreement](../../../../rocq/X64CheckAComparison.v) distinguishes
RDX = 1 from a live reply and keeps the machine exhaustion branch.
It identifies normal values, marked calls to the second phase and
non-fuel error codes when both computations remain active.

The initial dependency check stopped on extra imports.
[Five additional ABI modules](dependency-expansion.json) match the
worker-call audit. The [two planners](compare.py) agree on the
full selection of 1,802 modules and 27,245 imports. All 15 names in
the four new modules are listed. This is source preparation only.

`proof_acceptance=false` and `full_port_complete=false`.
