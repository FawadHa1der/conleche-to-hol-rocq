# Worker shutdown through the held entry runtime

The [fourth build](build.tar.gz) authenticated 1,716 prior compiles
and produced [seven further successful compiles](new-compiler-outputs.tar.gz).
The caller routing argument in SourceParallelWorkerHeldCountContinuation
now compiles. The run reached SourceParallelHeldEntryRuntime, module 1,723
of 1,738. SourceParallelWorkerRefinedFoundation stopped at line 62 because
Rocq could not infer the type of the task table values in put.

The draft now specifies a table of optional Task values. It also reuses
the routing theorem at the later read step. The queue count proof names
two imports and separates three equality patterns. These changes still
require compilation. No recursive kernel check ran.

A connection change invalidated the original command session. The
[process observation](connection-observation.json) records that the
driver and compiler survived. The driver wrote its own result and the
failed command receipt in the build directory. All command receipt hashes
and their evidence hashes were checked after completion. The driver shell
exit code was unavailable. The archives retain the original result and
the exact source copies seen by the runner.
