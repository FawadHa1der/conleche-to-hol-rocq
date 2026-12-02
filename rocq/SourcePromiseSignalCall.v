(** The literal handshake with foreign callers in the same shared state.
    Its execution projects to actual caller steps, preserving its caller's
    pending-record discipline. The finite progress result uses an available
    wait reference and an unowned mutex; competing-holder progress is not
    silently replaced by a fairness assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseSignalInstruction SourcePromiseSignalForeign
 SourcePromiseSignalGet SourcePromiseSignalMutex SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseClaimAcquired SourceTypedRefGetCall SourceSchedulerMutex SourceCommitSignalMutex.
Unset Implicit Arguments.
Module SourcePromiseSignalCall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Inductive Step:SourcePromiseSignalInstruction.State->SourcePromiseSignalInstruction.State->Prop:=
 |local:forall before after,SourcePromiseSignalInstruction.Step owner key before after->Step before after
 |foreign:forall s phase out,SourcePromiseSignalForeign.Step mode fuel pins ds hash parts base gate jobs owner s out->Step(SourcePromiseSignalInstruction.state s phase)(SourcePromiseSignalInstruction.state out phase).
Theorem projected before after:Step before after->SourcePromiseSignalInstruction.machine after=SourcePromiseSignalInstruction.machine before \/
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(SourcePromiseSignalInstruction.machine before)(SourcePromiseSignalInstruction.machine after).
Proof.
 intro Run;destruct Run.
 - exact(SourcePromiseSignalInstruction.projected mode fuel pins ds hash parts base gate jobs owner key _ _ H).
 - right;eapply SourcePromiseSignalForeign.actual;exact H.
Qed.
Theorem pending before after:Step before after->SourcePromiseCallerScheduler.pending(SourcePromiseSignalInstruction.machine after)owner=SourcePromiseCallerScheduler.pending(SourcePromiseSignalInstruction.machine before)owner.
Proof.
 intro Run;destruct Run.
 - rewrite(SourcePromiseSignalInstruction.pending owner key _ _ H);reflexivity.
 - eapply SourcePromiseSignalForeign.pending;exact H.
Qed.
Inductive Runs:SourcePromiseSignalInstruction.State->SourcePromiseSignalInstruction.State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem actual before after:Runs before after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseSignalInstruction.machine before)(SourcePromiseSignalInstruction.machine after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[constructor|].
 destruct(projected s mid First)as[Same|One];[rewrite<-Same;exact IH|eapply SourcePromiseCallerScheduler.more;[exact One|exact IH]].
Qed.
Theorem pending_history before after:Runs before after->SourcePromiseCallerScheduler.pending(SourcePromiseSignalInstruction.machine after)owner=SourcePromiseCallerScheduler.pending(SourcePromiseSignalInstruction.machine before)owner.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply pending;exact H]. Qed.
Theorem source before after:SourcePromiseSignalInstruction.Runs owner key before after->Runs before after.
Proof. intro Run;induction Run;[constructor|eapply more;[apply local;exact H|exact IHRun]]. Qed.
Lemma append before mid after:Runs before mid->Runs mid after->Runs before after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait before)->SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex before)->SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex before)=None->
 exists after,Runs(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state after SourcePromiseSignalInstruction.Done) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after owner=SourcePromiseCallerScheduler.pending before owner /\ SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)).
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
   exists after;split.
   + eapply append;[apply source;exact Get|eapply more;[apply local;apply SourcePromiseSignalInstruction.signal|apply source;exact Signal]].
   + split;[exact Final|split;[rewrite PendingLast,Pending;reflexivity|rewrite SchedulerLast;exact SchedulerSame]].
 - assert(Call:Runs(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state middle SourcePromiseSignalInstruction.Done)).
   { eapply append;[apply source;exact Get|eapply more;[apply local;apply SourcePromiseSignalInstruction.skip;exact Different|constructor]]. }
   exists middle;split;[exact Call|split;[exact Reached|split;[rewrite Pending;reflexivity|exact SchedulerSame]]].
Qed.
End Program.
End SourcePromiseSignalCall.
