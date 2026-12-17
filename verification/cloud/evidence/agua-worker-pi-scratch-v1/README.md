# Scratch geometry and values at insertion

The [geometry proof](../../../../rocq/AguaLPendingTempListPiGeometry.v)
tracks the selected slice at reached sites. It follows the eight
insertion callers, cursor changes, resets, allocations and promotion.
The [insertion proof](../../../../rocq/AguaLPendingTempListScratchFresh.v)
checks the values at each new scratch list, including the worker
vectors. The [composition](../../../../rocq/AguaLPendingTempListScratchRows.v)
retains the driver handoff and one [store premise](../../../../rocq/AguaLPendingTempListPiScratch.v).
A reached nonconstant high-tier write inside an existing live slice
must write a direct value. Proving this for the remaining writer sites
and establishing the separate worker execution facts remain open.

The [planners](comparison.json) matched on 6,191 sources and 83,176
direct imports. The 32 new files bring in seven earlier dependencies.
The three new roots join all earlier targets. The 127 pending files
include the new work and two grouped reports. The remaining 6,064
compiler candidates still require origin verification. The statements
and section premises have not been checked by the kernel.

`proof_acceptance=false`, `full_port_complete=false`.
