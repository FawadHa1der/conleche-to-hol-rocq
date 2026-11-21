(** A source count-read caller in the paired scheduler. Invocation,
    underlying raw steps, and delayed caller resumption are distinct.
    Resumption uses the retained returned value, never the current count. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceTypedRefAwait
 SourceTypedRefProtocol SourceTypedRefHistory SourceDeferredCountAwait
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceSchedulerDeferredLock
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredExecution
 SourceSchedulerDeferredActions.
Unset Implicit Arguments.
Import ListNotations.
Module SourceSchedulerCountReadCaller.
Inductive Control:=Running(program:SourceDeferredCallerProgram.Program)
 |Pending(next:nat->SourceDeferredCallerProgram.Program).
Section Payload.
Context(V:Type)(who:nat).
Record State:=mkState{shared:SourceSchedulerRawDeferredState.State V;control:Control}.
Definition Valid hash base gate ds jobs s:=SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(shared s) /\
 match control s with Running _=>True|Pending _=>SourceTypedRefAwait.Fits nat unit(SourceTypedRefAwait.Get nat unit)
 (SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who)end.
Definition invoked shared raw next:=mkState
 (SourceSchedulerRawDeferredInterleave.raw V shared(SourceDeferredConcurrentRefs.mkState
 (SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V shared))
 (SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V shared))raw))(Pending next).
Inductive Step hash base gate ds jobs:State->State->Prop:=
 |call:forall s next raw,control s=Running(SourceDeferredCallerProgram.ReadCount next)->
   SourceTypedRefHistory.invoke nat unit who SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))=Some raw->
   Step hash base gate ds jobs s(invoked(shared s)raw next)
 |frame:forall s next,SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(shared s)next->
   SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V next)=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s))->
   Step hash base gate ds jobs s(mkState next(control s))
 |raw:forall s next,SourceDeferredCountAwait.Step who(SourceSchedulerRawDeferredState.raw V(shared s))next->
   SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s)))->
   Step hash base gate ds jobs s(mkState(SourceSchedulerRawDeferredInterleave.raw V(shared s)next)(control s))
 |resume:forall s next value,control s=Pending next->
   SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who=SourceTypedRefProtocol.Returned(inl value)->
   Step hash base gate ds jobs s(mkState(shared s)(Running(next value))).
Theorem one hash base gate ds jobs s out:Valid hash base gate ds jobs s->Step hash base gate ds jobs s out->Valid hash base gate ds jobs out.
Proof.
 intros[Shared Local]Run;destruct Run as[s next raw At Call|s next Actual Frame|s next Actual Frame|s next value At Reply].
 - split.
   + eapply SourceSchedulerDeferredActions.read;[exact Shared|exact Call].
   + exact(SourceTypedRefAwait.invoked nat unit(SourceTypedRefAwait.Get nat unit)_ who raw Call).
 - split;[eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|exact Actual]|].
   cbn[control shared];destruct(control s);[exact I|rewrite Frame;exact Local].
 - split.
   + eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredCountAwait.projection who _ _ Actual))|exact Frame]].
   + cbn[control shared SourceSchedulerRawDeferredInterleave.raw SourceSchedulerRawDeferredState.raw];destruct(control s);[exact I|].
     eapply SourceDeferredCountAwait.fit;[exact Actual|exact Local].
 - split;[exact Shared|exact I].
Qed.
Theorem read_started hash base gate ds jobs shared next raw:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs shared->
 SourceTypedRefHistory.invoke nat unit who SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V shared))=Some raw->
 Valid hash base gate ds jobs(invoked shared raw next).
Proof.
 intros Shared Call;eapply one with(s:=mkState shared(Running(SourceDeferredCallerProgram.ReadCount next)));
 [split;[exact Shared|exact I]|eapply call;[reflexivity|exact Call]].
Qed.
Theorem pop_zero s:control s=Pending(fun value=>if Nat.eqb value 0 then SourceDeferredCallerProgram.Return None else
 SourceDeferredCallerProgram.Lock(SourceDeferredCallerProgram.Remove(fun answer=>match answer with
 |None=>SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return None)
 |Some key=>SourceDeferredCallerProgram.SubtractCount(SourceDeferredCallerProgram.Unlock(SourceDeferredCallerProgram.Return(Some key)))end)))->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who=SourceTypedRefProtocol.Returned(inl 0)->
 forall hash base gate ds jobs,Step hash base gate ds jobs s(mkState(shared s)(Running(SourceDeferredCallerProgram.Return None))).
Proof. intros At Reply hash base gate ds jobs;exact(resume hash base gate ds jobs s _ 0 At Reply). Qed.
Definition view s:=match control s with Running program=>program|Pending next=>SourceDeferredCallerProgram.ReadCount next end.
Theorem control_one hash base gate ds jobs s out:Step hash base gate ds jobs s out->exists events,
 SourceDeferredCallerProgram.Runs(view s)events(view out).
Proof.
 intro Run;destruct Run as[s next raw At Call|s next Actual Frame|s next Actual Frame|s next value At Reply].
 - exists[];unfold view;rewrite At;constructor.
 - exists[];constructor.
 - exists[];constructor.
 - exists[SourceDeferredCallerProgram.CountRead value];unfold view;rewrite At;
   eapply SourceDeferredCallerProgram.more;[constructor|constructor].
Qed.
Theorem shared_one hash base gate ds jobs s out:Step hash base gate ds jobs s out->
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(shared s)(shared out).
Proof.
 intro Run;destruct Run as[s next raw At Call|s next Actual Frame|s next Actual Frame|s next value At Reply].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.read;exact Call|reflexivity]|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[exact Actual|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredCountAwait.projection who _ _ Actual))|exact Frame]|constructor].
 - constructor.
Qed.
Inductive Runs hash base gate ds jobs:State->State->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Theorem preserved hash base gate ds jobs s out:Runs hash base gate ds jobs s out->Valid hash base gate ds jobs s->Valid hash base gate ds jobs out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact Before|exact H]]. Qed.
Theorem control_history hash base gate ds jobs s out:Runs hash base gate ds jobs s out->exists events,
 SourceDeferredCallerProgram.Runs(view s)events(view out).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH].
 - exists[];constructor.
 - destruct(control_one hash base gate ds jobs s mid First)as[first Prefix];destruct IH as[rest Suffix].
   exists(first++rest);eapply SourceDeferredCallerProgram.append;[exact Prefix|exact Suffix].
Qed.
End Payload.
End SourceSchedulerCountReadCaller.
Print Assumptions SourceSchedulerCountReadCaller.one.
Print Assumptions SourceSchedulerCountReadCaller.pop_zero.
Print Assumptions SourceSchedulerCountReadCaller.control_history.
