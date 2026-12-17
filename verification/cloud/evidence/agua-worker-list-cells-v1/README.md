# Check persistent list cells along the loaded worker path

This selection incorporates both roots from the unlaunched
[handoff plan](../agua-worker-list-handoff-v1/README.md). It adds
eight files to the same 6,054-module closure. No handoff-only
compiler build is required. [Both planners](compare.py) produced
the same plan and source pins for 6,062 modules and 79,904 imports.
[The timing comparison](comparison.json) covers source planning
only. The driver still requires both coqdep reports and the same
two compiler origins. The [ordered assumption queries](queries.log)
are grouped per file. No names were removed.

The proposed reduction follows the loaded check_a execution.
It tracks cells of a visible list row when its descriptor also
appears at handoff. Byte copies and narrow constants preserve the
width property. Nonconstant overlapping stores still require a
width argument. Successful nonempty tier-zero misses that survive
to handoff require an insertion proof. The last theorem seeks to
discharge spn_ls and intern_reserved_pins, leaving six producers.

Reproduce the source comparison from the repository root with
`python3 -B verification/cloud/evidence/agua-worker-list-cells-v1/compare.py`.
This is source selection only. Compiler and kernel checks are pending.
`proof_acceptance=false`, `full_port_complete=false`.
