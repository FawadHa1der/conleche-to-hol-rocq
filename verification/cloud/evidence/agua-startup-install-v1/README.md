# Buffered output and graph growth during installation

The [selection](delta.json) includes the [three grouped queries](../agua-worker-buffered-v1/README.md)
and adds three endpoints. Use this single selection for a diagnostic.
The [forecast](forecast.json) found 3,389 matching receipts and 99
compiles for 3,488 modules and 41,978 imports. Use the origin order in
the forecast and the full request plan as the delta base.

The [serial output draft](../../../../rocq/AguaLELFBufferedOutput.v)
connects the read fallback, buffer resizing, close, region setup and
checker entry to the main return. It tracks saved caller words, the
checker result, the branch, the exact request, the output jump and
status. The proof uses the remaining choices from each interval.

* `through_image` takes an image with the required ranges, load bias
  4,194,304, a reserved buffer and region, caller words, stack bounds
  and fewer than two jobs.
* `joint_output` supplies an explicit file and the caller words.
  As in the [entry witness](../x64-buffered-entry-v1/README.md), the
  region is pre-zeroed, with no Linux page alignment guarantee.
* Reads, allocation, close and output still use modeled services.
  The requested output bytes and a modeled service return do not
  establish an external write, process exit or a parallel run.

The [ordered installation draft](../../../../rocq/AguaLPendingGraphFold.v)
isolates the graph obligations at actual calls with their earlier
fold steps. The incoming pin comparison is read-only except for a
named block. Table reads, the cache flush, the pending queue append
and final compaction preserve the observations. The scratch proof
uses the actual entry and drop. Initial pin interning, the named
block, dispatch, promotion and persistent lifetimes remain open.

This is a source selection. Compilation and recursive checking remain
pending. `full_port_complete=false`.
