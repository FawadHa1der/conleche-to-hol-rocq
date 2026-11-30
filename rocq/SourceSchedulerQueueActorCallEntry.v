(** Literal queue calls can begin after the same actor's previous call
    returned. This pure control transition reads the actual release buffer,
    preserves all shared resources, and retains every other actor's state.
    Worker/commit placement of these entries is an enclosing obligation. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerActorQuiet
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram SourceDeferredCallerLockGrammar
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexExecution
 SourceSchedulerQueueActorCounterTicks SourceSchedulerRoutedState SourceSchedulerRawDeferredState.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCallEntry.
Inductive Call:=Pop|Defer(key:nat)|CollectedRelease.
Section Payload.
Context(V:Type).
Definition program call who s:=match call with
 |Pop=>SourceDeferredCallerProgram.pop|Defer key=>SourceDeferredCallerProgram.defer key|CollectedRelease=>SourceDeferredCallerProgram.release(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)end.
Definition enter call who s:=SourceSchedulerQueueActorState.mkState V(SourceSchedulerQueueActorState.shared V s)(fun actor=>if actor=?who then SourceSchedulerQueueActorState.Ready(program call who s)else SourceSchedulerQueueActorState.actors V s actor).
Theorem typed call who s:SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(program call who s).
Proof. destruct call;[apply SourceDeferredCallerLockGrammar.popped|apply SourceDeferredCallerLockGrammar.deferred|apply SourceDeferredCallerLockGrammar.released]. Qed.
Theorem selected call who s:SourceSchedulerQueueActorState.actors V(enter call who s)who=SourceSchedulerQueueActorState.Ready(program call who s).
Proof. unfold enter;cbn[SourceSchedulerQueueActorState.actors];rewrite Nat.eqb_refl;reflexivity. Qed.
Theorem selected_caller call who s:SourceSchedulerQueueActorState.caller V who(enter call who s)=SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerQueueActorState.shared V s)(program call who s).
Proof. unfold SourceSchedulerQueueActorState.caller;rewrite selected;reflexivity. Qed.
Theorem other call who s actor:actor<>who->SourceSchedulerQueueActorState.caller V actor(enter call who s)=SourceSchedulerQueueActorState.caller V actor s.
Proof. intro Different;unfold SourceSchedulerQueueActorState.caller,enter;cbn[SourceSchedulerQueueActorState.actors SourceSchedulerQueueActorState.shared];apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem valid call who s hash base gate ds jobs:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(enter call who s).
Proof.
 intros Valid actor;destruct(Nat.eq_dec actor who)as[Equal|Different].
 - subst actor;rewrite selected_caller;exact(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid).
 - rewrite other by exact Different;apply Valid.
Qed.
Theorem quiet call who s answer:SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.Quiet V(enter call who s).
Proof.
 intros At Quiet actor;destruct(Nat.eq_dec actor who)as[Equal|Different].
 - subst actor;rewrite selected_caller;pose proof(Quiet who)as Before;unfold SourceSchedulerQueueActorState.caller in Before;rewrite At in Before;exact Before.
 - rewrite other by exact Different;apply Quiet.
Qed.
Theorem protocol call who s answer:SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexExecution.Valid V s->SourceSchedulerQueueActorMutexExecution.Valid V(enter call who s).
Proof.
 intros At Protocol actor;destruct(Nat.eq_dec actor who)as[Equal|Different].
 - subst actor;rewrite selected_caller;pose proof(Protocol who)as Before;unfold SourceSchedulerQueueActorState.caller in Before;rewrite At in Before.
   destruct Before as[mode[Typed Phase]];pose proof(SourceDeferredCallerLockGrammar.return_free mode answer Typed)as Free;subst mode.
   exists SourceDeferredCallerLockGrammar.Free;split;[apply typed|exact Phase].
 - rewrite other by exact Different;apply Protocol.
Qed.
End Payload.
End SourceSchedulerQueueActorCallEntry.
Print Assumptions SourceSchedulerQueueActorCallEntry.quiet.
Print Assumptions SourceSchedulerQueueActorCallEntry.protocol.
