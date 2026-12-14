# Worker shutdown through wait entry

The [third build](build.tar.gz) authenticated 1,714 previous Linux
compiles and compiled SourceSchedulerQueueActorHeldReadPhases and
SourceParallelWorkerWaitEntryPhases. Their [compiler outputs](new-compiler-outputs.tar.gz)
are stored separately. The driver stopped at module 1,717 of 1,738.
SourceParallelWorkerHeldCountContinuation failed at line 170 because
rewriting could not see the routing projection under the caller's state.

The next draft uses congruence twice to project the given stability
equation. The [diagnostics](diagnostics.tar.gz) retain earlier trials.
No worker shutdown endpoint passed a recursive check in this build.
