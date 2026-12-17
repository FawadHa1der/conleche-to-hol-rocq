# Continue the same execution through install_fold_go

After the [count load](../x64-rom-all-pins-v1/README.md),
[the driver](../../../../rocq/X64DriverInstallFold.v) follows the argument
moves, counter guard and actual call, with explicit error, abort and
normal return cases. A successful return reaches the par_compact
continuation with both caller words retained. A [separate root](../../../../rocq/X64InstallFoldSource.v)
relates outcomes to the inlined and original checks.

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 1,784 sources and 26,812 imports.
All 1,702 candidate compiler imports match their original source rows.
The 82 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 34 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 23 roots.
`proof_acceptance=false`, `full_port_complete=false`.
