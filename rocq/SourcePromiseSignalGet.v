(** The literal commitWait.get path invokes a fresh read, executes its
    real reference ticks and consumes exactly the returned value before
    branching. Reference validity is derived from the initialized caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerResources SourcePromiseSignalInstruction
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceTypedRefProtocol SourceTypedRefTickRuns
 SourceTypedRefGetCall SourcePromiseClaimAcquired.
Unset Implicit Arguments.
Module SourcePromiseSignalGet.
Lemma reading_same s:SourcePromiseSignalInstruction.reading s(SourcePromiseSignalInstruction.wait s)=s.
Proof. destruct s as[shared pending];destruct shared as[body workers];destruct body;reflexivity. Qed.
Section Program.
Variables(owner key:nat).
Lemma append before mid after:SourcePromiseSignalInstruction.Runs owner key before mid->SourcePromiseSignalInstruction.Runs owner key mid after->SourcePromiseSignalInstruction.Runs owner key before after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourcePromiseSignalInstruction.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem ticks raw events out:SourceTypedRefTickRuns.Runs nat unit raw events out->forall before phase,SourcePromiseSignalInstruction.wait before=raw->
 SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before phase)(SourcePromiseSignalInstruction.state(SourcePromiseSignalInstruction.reading before out)phase).
Proof.
 intro Run;induction Run as[raw|raw actor event middle events out Tick Rest IH];intros before phase Reference.
 - rewrite<-Reference,reading_same;constructor.
 - eapply SourcePromiseSignalInstruction.more.
   + eapply SourcePromiseSignalInstruction.tick;rewrite Reference;exact Tick.
   + exact(IH(SourcePromiseSignalInstruction.reading before middle)phase eq_refl).
Qed.
Theorem call before events raw answer:SourceTypedRefGetCall.Call nat unit owner(SourcePromiseSignalInstruction.wait before)events raw answer->
 SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state(SourcePromiseSignalInstruction.reading before raw)(SourcePromiseSignalInstruction.Branch answer)).
Proof.
 intros[mid[Invoke[Ticks Reply]]].
 eapply SourcePromiseSignalInstruction.more;[apply SourcePromiseSignalInstruction.invoke;exact Invoke|].
 eapply append;[exact(ticks mid events raw Ticks(SourcePromiseSignalInstruction.reading before mid)SourcePromiseSignalInstruction.Waiting eq_refl)|].
 eapply SourcePromiseSignalInstruction.more;[apply SourcePromiseSignalInstruction.returned;exact Reply|constructor].
Qed.
End Program.
Section Complete.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait before)->
 exists after answer,SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state after(SourcePromiseSignalInstruction.Branch answer)) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourceTypedRefProtocol.threads(SourcePromiseSignalInstruction.wait after)owner=SourceTypedRefProtocol.Returned(inl answer) /\ SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before /\ SourcePromiseSignalInstruction.mutex after=SourcePromiseSignalInstruction.mutex before /\
 SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)).
Proof.
 intros Prefix Available.
 destruct(SourcePromiseCallerResources.initialized mode fuel pins ds hash parts base gate jobs before Prefix)as[[value Good]Rest].
 destruct(SourceTypedRefGetCall.complete nat unit owner(SourcePromiseSignalInstruction.wait before)value Good Available)
 as[events[raw[answer[Get[Bound[AfterRead Last]]]]]].
 pose proof(call owner key before events raw answer Get)as Run.
 destruct Get as[mid[Invoke[Ticks Reply]]].
 set(after:=SourcePromiseSignalInstruction.reading before raw).
 exists after,answer;split;[exact Run|split].
 - eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Run)].
 - split;[exact Reply|split;[reflexivity|split;reflexivity]].
Qed.
End Complete.
End SourcePromiseSignalGet.
