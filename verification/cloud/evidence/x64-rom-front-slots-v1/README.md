# Recover the outer caller slots through reserved-pins publication

[The new driver](../../../../rocq/X64DriverCheckASlots.v) starts with
the inputs of [the earlier trace](../x64-rom-reserved-return-v1/README.md).
It follows the cap spill, presize operations, reader, vector and sibling
calls. Its successful publication branch retains both stack words,
slot 7 containing the return address and slot 0 containing zero.
The [earlier frontend selection](../x64-rom-front-pair-v1/README.md)
is a prerequisite.

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 1,760 sources and 26,238 imports.
All 1,702 candidate compiler imports match their original source rows.
The 58 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 39 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 16 roots.
`proof_acceptance=false`, `full_port_complete=false`.
