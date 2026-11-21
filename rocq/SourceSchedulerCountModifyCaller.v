(** Source deferred count updates retain their exact increment or
    decrement callback and caller continuation. The unit response is
    recovered from the actual pending invocation before resumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceTypedRefAwait SourceTypedRefProtocol SourceTypedRefHistory
 SourceDeferredCountModifyAwait SourceDeferredConcurrentRefs SourceDeferredStageCallbacks SourceSchedulerDeferredLock
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredExecution SourceSchedulerDeferredActions.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCountModifyCaller.
Inductive Operation:=Add(amount:nat)|Subtract.
Definition callback op value:unit*nat:=match op with Add amount=>(tt,value+amount)|Subtract=>(tt,value-1)end.
Definition program op next:=match op with Add amount=>SourceDeferredCallerProgram.AddCount amount next|Subtract=>SourceDeferredCallerProgram.SubtractCount next end.
Inductive Control:=Running(body:SourceDeferredCallerProgram.Program)|Pending(op:Operation)(next:SourceDeferredCallerProgram.Program).
Section Payload.
Context(V:Type)(who:nat).
Record State:=mkState{shared:SourceSchedulerRawDeferredState.State V;control:Control}.
Definition Valid hash base gate ds jobs s:=SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(shared s) /\ match control s with
 |Running _=>True|Pending op _=>SourceTypedRefAwait.Fits nat unit(SourceTypedRefAwait.Modify nat unit(callback op))(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who)end.
Definition invoked shared raw local:=mkState(SourceSchedulerRawDeferredInterleave.raw V shared(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V shared))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V shared))raw))local.
Inductive Step hash base gate ds jobs:State->State->Prop:=
 |call:forall s op next raw,control s=Running(program op next)->SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s)))=Some(who,callback op)->
   SourceTypedRefHistory.invoke nat unit who(SourceTypedRefHistory.ModifyGet(callback op))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))=Some raw->Step hash base gate ds jobs s(invoked(shared s)raw(Pending op next))
 |frame:forall s next,SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(shared s)next->SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V next)=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s))->
   Step hash base gate ds jobs s(mkState next(control s))
 |raw:forall s next,SourceDeferredCountModifyAwait.Step who(SourceSchedulerRawDeferredState.raw V(shared s))next->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s)))->
   Step hash base gate ds jobs s(mkState(SourceSchedulerRawDeferredInterleave.raw V(shared s)next)(control s))
 |resume:forall s op next,control s=Pending op next->SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who=SourceTypedRefProtocol.Returned(inr tt)->
   Step hash base gate ds jobs s(mkState(shared s)(Running next)).
Theorem one hash base gate ds jobs s out:Valid hash base gate ds jobs s->Step hash base gate ds jobs s out->Valid hash base gate ds jobs out.
Proof.
 intros[Shared Local]Run;destruct Run as[s op next raw At Permit Call|s next Actual Frame|s next Actual Frame|s op next At Reply].
 - split;[eapply SourceSchedulerDeferredActions.write_count;[exact Shared|exact Permit|exact Call]|].
   exact(SourceTypedRefAwait.invoked nat unit(SourceTypedRefAwait.Modify nat unit(callback op))_ who raw Call).
 - split;[eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|exact Actual]|].
   cbn[control shared];destruct(control s);[exact I|rewrite Frame;exact Local].
 - split.
   + eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredCountModifyAwait.projection(callback Subtract)who _ _ Actual))|exact Frame]].
   + cbn[control shared SourceSchedulerRawDeferredInterleave.raw SourceSchedulerRawDeferredState.raw];destruct(control s);[exact I|eapply SourceDeferredCountModifyAwait.fit;[exact Actual|exact Local]].
 - split;[exact Shared|exact I].
Qed.
Definition view s:=match control s with Running body=>body|Pending op next=>program op next end.
Theorem control_one hash base gate ds jobs s out:Step hash base gate ds jobs s out->exists events,SourceDeferredCallerProgram.Runs(view s)events(view out).
Proof.
 intro Run;destruct Run as[s op next raw At Permit Call|s next Actual Frame|s next Actual Frame|s op next At Reply].
 - exists[];unfold view;rewrite At;constructor.
 - exists[];constructor.
 - exists[];constructor.
 - unfold view;rewrite At;destruct op as[amount|].
   + exists[SourceDeferredCallerProgram.Added amount];eapply SourceDeferredCallerProgram.more;[constructor|constructor].
   + exists[SourceDeferredCallerProgram.Subtracted];eapply SourceDeferredCallerProgram.more;[constructor|constructor].
Qed.
Theorem ready hash base gate ds jobs s op next reply:Valid hash base gate ds jobs s->control s=Pending op next->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who=SourceTypedRefProtocol.Returned reply->Step hash base gate ds jobs s(mkState(shared s)(Running next)).
Proof.
 intros[Shared Local]At Reply;rewrite At in Local;destruct(SourceTypedRefAwait.modify_reply nat unit(callback op)_ who reply Local Reply)as[answer Equal].
 destruct answer;rewrite Equal in Reply;eapply resume;[exact At|exact Reply].
Qed.
End Payload.
End SourceSchedulerCountModifyCaller.
Print Assumptions SourceSchedulerCountModifyCaller.one.
Print Assumptions SourceSchedulerCountModifyCaller.ready.
