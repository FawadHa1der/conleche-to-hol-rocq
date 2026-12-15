# Main-first installation loop with reporting disabled

Source plan only. The [plan](plan.json) has 1,751 modules and 20,484
project imports. The 35 targets include the entire [singleton
selection](../main-stop-singleton-v1/README.md). This extends that
selection by four modules, so one incremental run can cover both.

* StopPublish retains other records during activation, publication,
  the wakeup signal and actual release.
* StopNextInstall carries one direct claim through checking, resolution,
  publication and release. It keeps higher records prepared.
* StopNextGet handles private timings, counters and the next record read.
* StopQuietLoop uses the preceding steps to propose a Main-first run
  for any list and positive partition count. The desired result equates
  a returned verdict with the serial installation result. Misprediction
  remains possible.

This schedule allows Main to act before the workers. It does not handle
arbitrary contention, all interleavings, worker termination, a complete
runtime identity proof or all outcomes. Run the Main profile with
`main-stop-reachable-v1` as an origin. Compilation, correspondence
review and kernel checking remain open. `full_port_complete=false`.
