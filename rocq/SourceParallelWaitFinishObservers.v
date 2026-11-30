(** The commit reader's final waitDone unlock/reset leaves every other
    previously available caller eligible for its subsequent source work. *)
From ConLeche Require Import SourceParallelInstallBody SourceParallelWaitFinish SourceTypedRefGetCall SourceTypedRefSwapObservers
 SourceSchedulerMutexCallerFrames SourceCommitSignalMutex.
Unset Implicit Arguments.
Module SourceParallelWaitFinishObservers.
Theorem actual who s countersBefore t0 t1 out countersAfter:
 SourceParallelWaitFinish.Run who s countersBefore t0 t1 out countersAfter->
 (forall observer,SourceTypedRefGetCall.Available nat unit observer(SourceParallelInstallBody.waiting s)->
   SourceTypedRefGetCall.Available nat unit observer(SourceParallelInstallBody.waiting out)) /\
 (forall observer,observer<>who->SourceCommitSignalMutex.Free observer(SourceParallelInstallBody.mutex s)->
   SourceCommitSignalMutex.Free observer(SourceParallelInstallBody.mutex out)).
Proof.
 intros(resetEvents & old & counterEvents & value & Unlock & Swap & Clock & Modified & Promises & Scheduler);split.
 - intros observer Available;eapply SourceTypedRefSwapObservers.complete;[exact Swap|exact Available].
 - intros observer Different Free;unfold SourceCommitSignalMutex.Free;
   rewrite(SourceSchedulerMutexCallerFrames.unlocked _ who _ Unlock observer Different);exact Free.
Qed.
End SourceParallelWaitFinishObservers.
Print Assumptions SourceParallelWaitFinishObservers.actual.
