(** Each literal waitDone iteration projects to its actual shared
    scheduler execution; finish and sleep retain that shared endpoint. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitIteration SourceParallelWaitFinish
 SourceParallelWaitMutex SourceSchedulerQueueActorAmbientExecution.
Unset Implicit Arguments.
Module SourceParallelWaitIterationExecution.
Theorem actual ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter result:
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter result->
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out).
Proof.
 intros(observed & answer & Read & Actual & Promises & Waiting & Mutex & Branch);destruct answer as[packet|].
 - destruct Branch as[Finish Result];destruct Finish as(resetEvents & old & counterEvents & value & Unlock & Swap & Clock & Modified & SamePromises & SameScheduler).
   rewrite SameScheduler;exact Read.
 - destruct Branch as(Wait & Frame & Counters & Result);destruct Frame as(SamePromises & SameScheduler & SameWaiting).
   rewrite SameScheduler;exact Read.
Qed.
End SourceParallelWaitIterationExecution.
Print Assumptions SourceParallelWaitIterationExecution.actual.
