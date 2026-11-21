(** The source lock call separates requesting the mutex from acquiring
    it. Waiting callers retain their own acquiring phase while other
    source operations execute; acquisition alone advances the continuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceSchedulerMutex SourceSchedulerDeferredLock
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution SourceSchedulerDeferredActions SourceDeferredConcurrentRefs.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDeferredLockCaller.
Lemma requested who s out:SourceSchedulerMutex.begin who s=Some out->SourceSchedulerMutex.threads out who=SourceSchedulerMutex.Acquiring.
Proof.
 unfold SourceSchedulerMutex.begin;destruct(SourceSchedulerMutex.threads s who);try discriminate;intro Run;injection Run as Out;subst out;
 cbn[SourceSchedulerMutex.local SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same.
Qed.
Inductive Control:=Running(program:SourceDeferredCallerProgram.Program)|Waiting(next:SourceDeferredCallerProgram.Program).
Section Payload.
Context(V:Type)(who:nat).
Record State:=mkState{shared:SourceSchedulerRawDeferredState.State V;control:Control}.
Definition phase s:=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s))))who.
Definition Valid hash base gate ds jobs s:=SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(shared s) /\ match control s with
 |Running _=>True|Waiting _=>phase s=SourceSchedulerMutex.Acquiring end.
Inductive Step hash base gate ds jobs:State->State->Prop:=
 |call:forall s next mutex,control s=Running(SourceDeferredCallerProgram.Lock next)->SourceSchedulerMutex.begin who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s))))=Some mutex->
   Step hash base gate ds jobs s(mkState(SourceSchedulerDeferredActions.sync V(shared s)mutex)(Waiting next))
 |frame:forall s next,SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(shared s)next->
   SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V next)))who=phase s->Step hash base gate ds jobs s(mkState next(control s))
 |acquire:forall s next mutex,control s=Waiting next->SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s))))=Some mutex->
   Step hash base gate ds jobs s(mkState(SourceSchedulerDeferredActions.sync V(shared s)mutex)(Running next)).
Theorem one hash base gate ds jobs s out:Valid hash base gate ds jobs s->Step hash base gate ds jobs s out->Valid hash base gate ds jobs out.
Proof.
 intros[Shared Local]Run;destruct Run as[s next mutex At Call|s next Actual Frame|s next mutex At Acquire].
 - split;[eapply SourceSchedulerDeferredActions.requested;[exact Shared|exact Call]|exact(requested who _ mutex Call)].
 - split;[eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|exact Actual]|].
   cbn[control];destruct(control s);[exact I|change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V next)))who=SourceSchedulerMutex.Acquiring);rewrite Frame;exact Local].
 - split;[eapply SourceSchedulerDeferredActions.acquired;[exact Shared|exact Acquire]|exact I].
Qed.
Definition view s:=match control s with Running program=>program|Waiting next=>SourceDeferredCallerProgram.Lock next end.
Theorem control_one hash base gate ds jobs s out:Step hash base gate ds jobs s out->exists events,SourceDeferredCallerProgram.Runs(view s)events(view out).
Proof.
 intro Run;destruct Run as[s next mutex At Call|s next Actual Frame|s next mutex At Acquire].
 - exists[];unfold view;rewrite At;constructor.
 - exists[];constructor.
 - exists[SourceDeferredCallerProgram.Locked];unfold view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
Qed.
End Payload.
End SourceSchedulerDeferredLockCaller.
Print Assumptions SourceSchedulerDeferredLockCaller.one.
Print Assumptions SourceSchedulerDeferredLockCaller.control_one.
