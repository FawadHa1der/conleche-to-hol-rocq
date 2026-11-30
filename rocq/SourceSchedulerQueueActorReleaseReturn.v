(** Consume only the continuation actually returned by release. The guard
    requires its entire retained buffer to be exactly that optional item;
    no unreleased ready work can be silently discarded at this boundary.
    Queue actors and every physical reference remain unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRouting SourceSchedulerRawDeferredInterleave
 SourceSchedulerRawDeferredState SourceSchedulerReleaseRouting SourceSchedulerRoutedState SourceSchedulerReadyBuffers
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceDeferredCallerProgram SourceSchedulerQueueActorRetainedRelease SourceSchedulerReadyRecords.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorReleaseReturn.
Definition kept(answer:option nat):list nat:=match answer with Some key=>[key]|None=>[]end.
Lemma first_kept xs:firstn 1 xs=kept(hd_error xs).
Proof. destruct xs;reflexivity. Qed.
Section Payload.
Context(V:Type).
Definition consume who s:=SourceSchedulerQueueActorRouting.replace V s
 (SourceSchedulerRawDeferredInterleave.route V(SourceSchedulerQueueActorState.shared V s)
 (SourceSchedulerReleaseRouting.consume V who(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s)))).
Inductive Step who answer:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |returned:forall s,
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=kept answer->Step who answer s(consume who s).
Theorem actual hash base gate ds jobs who answer s out:Step who answer s out->
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out.
Proof. intro Run;destruct Run;apply SourceSchedulerQueueActorAmbientExecution.primitive;apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.consume. Qed.
Theorem frame who s:
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V(consume who s))who=[] /\
 SourceSchedulerQueueActorCounterTicks.scheduler V(consume who s)=SourceSchedulerQueueActorCounterTicks.scheduler V s /\
 SourceSchedulerQueueActorCounterTicks.receipts V(consume who s)=SourceSchedulerQueueActorCounterTicks.receipts V s /\
 SourceSchedulerQueueActorState.actors V(consume who s)=SourceSchedulerQueueActorState.actors V s /\
 SourceSchedulerQueueActorCounterTicks.Physical V s(consume who s).
Proof. split;[apply SourceSchedulerReadyBuffers.same|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;reflexivity]]]]. Qed.
Theorem free who s:SourceSchedulerQueueActorAmbientCalls.Free V who s->SourceSchedulerQueueActorAmbientCalls.Free V who(consume who s).
Proof. exact(fun x=>x). Qed.
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=kept answer->
 Step who answer s(consume who s) /\
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s(consume who s) /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs(consume who s).
Proof.
 intros Before At Buffer;assert(Run:Step who answer s(consume who s))by(constructor;assumption).
 split;[exact Run|split;[eapply actual;exact Run|eapply SourceSchedulerQueueActorAmbientExecution.one;[eapply actual;exact Run|exact Before]]].
Qed.
End Payload.
End SourceSchedulerQueueActorReleaseReturn.
Print Assumptions SourceSchedulerQueueActorReleaseReturn.complete.
