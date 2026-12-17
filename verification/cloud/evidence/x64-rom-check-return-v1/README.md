# Carry a reserved return through the two normal check_a exits

The [byte comparison](install_compact_bytes.py) matches
[19 instructions and five transfers](bytes.json) covering 95 bytes
across installation, par_compact, the result branch and return.
These include the installation call bytes. Overlapping comparisons
do not increase coverage.

[The driver](../../../../rocq/X64DriverCheckAComplete.v) starts with
ReaderInputs, Setup and the reserved-return trace on the same stream.
It separates exhaustion, plain error, abort and normal outcomes.
The two normal paths report a return address, stack distance, table,
fuel bound, memory, image and source results. This is conditional on
the starting trace. The surrounding driver and external ABI remain
separate obligations.

The proof of release56_sp now unfolds word addition to use
`Z.add_comm` directly. The unqualified helper in the earlier draft
was outside the imports. Inverting that one tactic reproduces
the original digest. The new file X64DriverCheckAReturn uses the
binder AbortCase to avoid a conflict with a Rocq command.

Retain both compiled reports for 99 names and the [448 merged queries](../x64-rom-front-audit-v1/README.md).
Check those together with the new 46-name report.

The [targeted and full planners](compare.py) produce byte-identical
[plans](comparison.json) with 1,787 sources and 27,045 imports.
All 1,702 candidate compiler imports match their original source rows.
The 85 new compiler inputs include the earlier pending selections.
The [grouped report](queries.json) covers all 46 public theorems in
these additional proof files.

These are source checks. Compilation, closed assumption reports
and recursive kernel checking are pending. Retain all 18 roots.
`proof_acceptance=false`, `full_port_complete=false`.
