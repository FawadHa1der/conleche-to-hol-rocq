# Persistent list rows and the allocation cursor

The [proposed bound](../../../../rocq/AguaLPendingTempListAfterFrontierInsert.v)
places the end of a surviving, nonempty ls_push slice at or below
the allocation cursor at the actual insertion call. The store proof
uses the bound across resets, cursor updates and parser writes. For
pool_copy0 retain the earlier cursor from before the allocation.

The [new conditional theorem](../../../../rocq/AguaLPendingTempListAfterFrontierStores.v)
handles the six writers from the [pi_ls selection](../agua-worker-list-pi-v1/README.md).
Its remaining hypotheses include the insertion bound and promotion
widths. The [promotion draft](../agua-worker-pi-leaves-v1/README.md)
reduces those widths to constructor tables and untagged input
widths. Initial invariants, worker order and installation remain open.

The [planners](comparison.json) agree on all 6,131 sources and
81,839 imports, including 15 additions. Keep the 12 earlier targets
and add the frontier store theorem. The 67 pending compilations are
outside any accepted kernel audit.

`proof_acceptance=false`, `full_port_complete=false`.
