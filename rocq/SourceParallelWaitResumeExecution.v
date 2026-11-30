(** Project actual installer signaling, reader reacquisition and the
    completed waiting iteration to the shared scheduler history. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResume SourceParallelWaitIterationExecution
 SourceParallelWaitMutex SourceSchedulerQueueActorAmbientExecution.
Unset Implicit Arguments.
Module SourceParallelWaitResumeExecution.
Theorem actual ds hash base gate jobs worker reader key packet s countersBefore t0 t1 out countersAfter:
 SourceParallelWaitResume.Run ds hash base gate jobs worker reader key packet s countersBefore t0 t1 out countersAfter->
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out).
Proof.
 intros(signaled & locked & Signal & SignaledPromises & SignaledShared & Acquire & Frame & Finished).
 destruct Frame as(LockedPromises & LockedShared & LockedWaiting).
 pose proof(SourceParallelWaitIterationExecution.actual ds hash base gate jobs reader key locked countersBefore t0 t1 out countersAfter _ Finished)as Actual.
 rewrite LockedShared,SignaledShared in Actual;exact Actual.
Qed.
End SourceParallelWaitResumeExecution.
Print Assumptions SourceParallelWaitResumeExecution.actual.
