(** Complete the actual commit-wait read/branch/lock/unlock/notification,
    retaining its source instruction trace and restoring the caller resources.
    Scheduler and promise preservation follow at every local instruction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseSignalInstruction
 SourcePromiseSignalGet SourcePromiseSignalMutex SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourceTypedRefGetCall SourceCommitSignalMutex SourceSchedulerMutex SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseSignalFinish.
Lemma promises owner key before after:SourcePromiseSignalInstruction.Step owner key before after->
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseSignalInstruction.machine after)))=
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseSignalInstruction.machine before))).
Proof. intro Run;destruct Run;reflexivity. Qed.
Lemma promise_history owner key before after:SourcePromiseSignalInstruction.Runs owner key before after->
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseSignalInstruction.machine after)))=
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseSignalInstruction.machine before))).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply promises;exact H]. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait before)->SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex before)->SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex before)=None->
 exists after,SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state after SourcePromiseSignalInstruction.Done) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before /\
 SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait after) /\
 SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex after) /\ SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex after)=None.
Proof.
 intros Prefix WaitFree MutexFree Unowned.
 destruct(SourcePromiseSignalGet.complete mode fuel pins ds hash parts base gate jobs owner key before Prefix WaitFree)
 as[middle[answer[Get[Reached[Reply[Pending[MutexSame SchedulerSame]]]]]]].
 destruct(Nat.eq_dec answer(S key))as[Equal|Different].
 - subst answer.
   assert(Free:SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex middle))by(rewrite MutexSame;exact MutexFree).
   assert(Owner:SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex middle)=None)by(rewrite MutexSame;exact Unowned).
   destruct(SourcePromiseSignalMutex.complete mode fuel pins ds hash parts base gate jobs owner key middle Reached Free Owner)
   as[after[Signal[Final[Unlocked[Released[PendingLast[WaitSame SchedulerLast]]]]]]].
   assert(Call:SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state after SourcePromiseSignalInstruction.Done)).
   { eapply SourcePromiseSignalGet.append;[exact Get|eapply SourcePromiseSignalInstruction.more;[apply SourcePromiseSignalInstruction.signal|exact Signal]]. }
   exists after;split;[exact Call|split;[exact Final|split;[rewrite PendingLast;exact Pending|split;[rewrite SchedulerLast;exact SchedulerSame|split]]]].
   + exact(promise_history owner key _ _ Call).
   + split;[unfold SourceTypedRefGetCall.Available;rewrite WaitSame;right;eexists;exact Reply|split;[right;exact Released|exact Unlocked]].
 - assert(Call:SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state middle SourcePromiseSignalInstruction.Done)).
   { eapply SourcePromiseSignalGet.append;[exact Get|eapply SourcePromiseSignalInstruction.more;[apply SourcePromiseSignalInstruction.skip;exact Different|constructor]]. }
   exists middle;split;[exact Call|split;[exact Reached|split;[exact Pending|split;[exact SchedulerSame|split]]]].
   + exact(promise_history owner key _ _ Call).
   + split;[right;eexists;exact Reply|rewrite MutexSame;split;assumption].
Qed.
End Program.
End SourcePromiseSignalFinish.
