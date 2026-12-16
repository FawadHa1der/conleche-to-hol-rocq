# Worker interner and pool call reduction

The [previous diagnostic](../agua-live-rows-v3/README.md) supplies
6,830 verified successes. The two explicit unfoldings of invoke need
local transparency at the start of the proof, including the blocked
pool-row helper. All prior import edges remain unchanged.

The [delta](delta.json) is relative to the [shared plan](../agua-output-report-v1/delta.json).
See the [first diagnostic](../agua-live-rows-v1/README.md) for expansion.
`full_port_complete=false`.

The [diagnostic](driver.log) newly compiled WorkerInternerViews,
WorkerInterns and their push report, bringing the [verified total](check-origins.log)
to 6,833. The [archived failure](verify.json) in WorkerPoolRows
used the loop body where the recursive continuation was required.
Seven modules were blocked. The [next attempt](../agua-live-rows-v5/README.md)
supplies that continuation explicitly. No new kernel result.
