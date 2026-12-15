# From commit-loop calls to worker shutdown

This compile-only diagnostic selected 1,743 modules for 27 targets. The
[plan](plan.json) and [pins](pins.json) cover the full closure. Both
dependency checks passed. The incremental runner authenticated 1,738
earlier compiles from [cleanup v9](../main-stop-cleanup-v9/README.md).
It then compiled the five new modules below. The 13 printed assumption
queries reported closure under the global context. This run did not
invoke the recursive kernel checker.

| Module | Seconds | Scope |
| --- | ---: | --- |
| SourceParallelWorkerStopOpen | 43.08 | Opening the stop cell when held by a worker |
| SourceParallelWorkerStopRun | 37.26 | A bounded enabled stop schedule |
| SourceParallelWorkerStopCaller | 38.14 | Normal and exceptional post-commit steps for histories without acquisition calls |
| SourceParallelWorkerStopAcquired | 41.97 | Framing wait, publication and self-install effects across actual acquisition calls |
| SourceParallelWorkerStopMutex | 37.76 | Releasing the scheduler mutex from specific idle-worker states and reaching the next stop PC within 12 steps |

The acquired-call proof starts at an initialized worker prefix and assumes
a completed commit loop and an uncontended scheduler mutex. It keeps the
concrete call list. Its worker and mixed-runtime executions end at the same
state. The normal theorem additionally needs a quiet reporting stride and
an accessible report reference. The exceptional path handles a loop fault.
Neither establishes eventual completion for arbitrary scheduling, nor
the correspondence of all foreign actions to the enclosing worker PCs.

This build ran on a hash-verified selection of source files while the Git
transfer was active. The [driver log](driver.log), launch and terminal tool
returns are retained. The [build archive](build.tar.gz) contains the exact
sources, controls, markers, command evidence and result. The [object
archive](new-compiler-outputs.tar.gz) contains just the five new outputs.
Recover omitted objects from the named origin using each marker's exact
SHA-256. The subsequent attempts use this build as a compiler origin.

`full_port_complete=false`.
