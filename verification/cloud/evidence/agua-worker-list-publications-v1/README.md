# Allocation at list publication

The [new source](../../../../rocq/AguaLPendingTempListAfterPublish.v)
follows the actual insertion sites to bound surviving nonempty slices
by the allocation cursor. The [joined result](../../../../rocq/AguaLPendingTempListAfterPublished.v)
uses this obligation for the [six store cases](../agua-worker-list-frontier-v1/README.md).
It still requires the remaining promotion facts, the initial handoff
and the separate execution, table and order hypotheses in `both`.

The full and incremental [source plans](comparison.json) agree on
6,137 modules and 82,007 imports. The selection retains the 13 earlier
targets and adds the joined theorem. All six additions and 67 other
pending modules still require compilation and recursive checking.
The 6,064 earlier compiler candidates require origin verification.

`proof_acceptance=false`, `full_port_complete=false`.
