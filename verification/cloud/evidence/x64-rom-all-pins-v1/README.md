# Follow intern_all_pins and load the installation count

The [static check](all_pins_bytes.py) compares [54 bytes](bytes.json)
in two linked blocks, including the previously inspected 20-byte call
site. [The driver](../../../../rocq/X64DriverAllPins.v) extends the
[frontend decision](../x64-rom-front-decision-v1/README.md).
It keeps both the exhausted and error outcomes. The successful branch
uses the actual ABI length of array 67 to exclude the empty load,
executes six count instructions on the original choice stream and
reaches the argument setup for install_fold_go.

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 1,776 sources and 26,634 imports.
All 1,702 candidate compiler imports match their original source rows.
The 74 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 41 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 20 roots.
`proof_acceptance=false`, `full_port_complete=false`.
