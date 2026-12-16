# Carry the value-group decode across actual visits

[This selection](delta.json) adds one [integration draft](../../../../rocq/AguaLPendingGuardIntegration.v)
to the [guard frame plan](../agua-pending-guard-graphs-v1/README.md).
It uses the same [print request base](../agua-elf-print-request-v1/plan.json).
It is the superset to try first. There is no need to compile the earlier
guard plans separately. The graph has 3,194 modules and 37,651 imports.

The draft strengthens the relation with the physical decode from the
visit, tracks it through the intermediate checker calls and derives
the corresponding premise of AguaLPendingReady.reduce. The remaining
premises include graph extension and cache reset, simulations of infer,
weak head normalization and definitional equality, and justification
of the guard cache and four predicate results at each successful call.

The combined draft with the linked frontend and mmap return selects
5,535 distinct modules. Verify the exact sources and imports again
after any compiler repairs. No compile or audit credit is claimed.
`full_port_complete=false`.
