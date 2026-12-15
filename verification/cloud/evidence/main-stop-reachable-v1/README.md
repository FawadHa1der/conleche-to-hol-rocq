# A first progress-report fault from initialized workers

This [compiler diagnostic](driver.log) rechecked the [1,743 earlier
modules](../main-stop-acquired-v4/README.md) and compiled
SourceParallelWorkerStopReachable in 52.83 seconds. It covers 28
targets and 20,202 imports. The [build](build.tar.gz) includes all
sources, the dependency reports, markers, receipts and logs.
Only the [one new object](new-compiler-outputs.tar.gz) is stored here.
The two printed queries reported closure under the global context.

The earlier exceptional theorem starts from a completed commit loop with
a free mutex. Here the proof constructs those conditions. For a nonempty
declaration list, positive stride and any number of jobs, Main can finish
the first two clock reads and fail while writing or flushing the progress
report. The witness starts from the initial worker state, reaches drain
registration, initializes counters and takes the exception path. It ends
stopped, with readable slots and the original report reference. The
claim and control witnesses refer to the same final state.

This schedule runs Main before any worker. It does not prove fairness,
general contention, a successful acquisition or termination of all runs.
Recursive kernel checking remains pending. `full_port_complete=false`.
