(** The source idle branch now connects actual lock entry, stop get,
    optional deferred-count get and wait/unlock. The result is either a
    real sleeping registration or a released caller ready to recheck stop;
    it includes the exact shared execution and retained source branch.
    No wakeup, fairness, or entire worker termination is asserted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorAmbientProjection SourceSchedulerQueueActorIdleEntryFramed SourceSchedulerQueueActorIdleDecision
 SourceSchedulerQueueActorIdleExitFramed SourceSchedulerQueueActorMutexProtocol SourceDeferredCallerProgram
 SourceDeferredCallerLockGrammar SourceSchedulerMutex SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution
 SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol SourceSchedulerNextReadyControl.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorIdlePathFramed.
Definition sleeping(count:option nat):bool:=match count with None=>false|Some value=>value=?0 end.
Definition returned(answer count:option nat):=match count with None=>answer|Some value=>Some value end.
Theorem source_exit n low high stopped count choice:
 SourceSchedulerQueueActorIdleDecision.SourcePath n low high stopped count choice->
 SourceSchedulerNextReadyControl.advance n choice(if sleeping count then SourceSchedulerNextReadyControl.Waited else SourceSchedulerNextReadyControl.Unlocked)=
 Some(SourceSchedulerNextReadyControl.mkState low high(if sleeping count then SourceSchedulerNextReadyControl.Sleeping else SourceSchedulerNextReadyControl.Stop)).
Proof.
 intros[middle[First Last]];destruct count as[value|].
 - destruct Last as[Flag Last];subst stopped;cbn[SourceSchedulerNextReadyControl.advance SourceSchedulerNextReadyControl.phase SourceSchedulerNextReadyControl.next SourceSchedulerNextReadyControl.lo SourceSchedulerNextReadyControl.hi]in First;injection First as Equal;subst middle.
   cbn[SourceSchedulerNextReadyControl.advance SourceSchedulerNextReadyControl.phase SourceSchedulerNextReadyControl.next SourceSchedulerNextReadyControl.lo SourceSchedulerNextReadyControl.hi]in Last;injection Last as Equal;subst choice.
   unfold sleeping;destruct(value=?0);reflexivity.
 - destruct Last as[Flag Last];subst stopped choice;cbn[SourceSchedulerNextReadyControl.advance SourceSchedulerNextReadyControl.phase SourceSchedulerNextReadyControl.next SourceSchedulerNextReadyControl.lo SourceSchedulerNextReadyControl.hi]in First;injection First as Equal;subst middle;reflexivity.
Qed.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs n low high s who answer stop value:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 SourceTypedRefProtocol.Good value stop->SourceSchedulerStopReference.Safe stop->SourceSchedulerStopProgress.Available who stop->
 exists locked checked out stopOut events stopped count choice,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s locked /\ SourceSchedulerStopReference.Runs stop events stopOut /\
 SourceTypedRefProtocol.threads stopOut who=SourceTypedRefProtocol.Returned(inl stopped) /\ SourceSchedulerStopReference.Safe stopOut /\ (exists last,SourceTypedRefProtocol.Good last stopOut) /\
 SourceSchedulerQueueActorIdleDecision.SourcePath n low high stopped count choice /\ SourceSchedulerQueueActorIdleDecision.ReadPath V hash base gate ds jobs who locked count checked /\
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs checked out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(returned answer count)) /\
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerQueueActorIdleExitFramed.result_phase(sleeping count) /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None /\
 SourceSchedulerNextReadyControl.advance n choice(if sleeping count then SourceSchedulerNextReadyControl.Waited else SourceSchedulerNextReadyControl.Unlocked)=
 Some(SourceSchedulerNextReadyControl.mkState low high(if sleeping count then SourceSchedulerNextReadyControl.Sleeping else SourceSchedulerNextReadyControl.Stop)) /\ SourceSchedulerQueueActorPopFrames.Frame V s out.
Proof.
 intros Before At Phase Unowned StopGood StopSafe Available.
 destruct(SourceSchedulerQueueActorIdleEntryFramed.complete V hash base gate ds jobs s who answer Before At Phase Unowned)
 as[locked[Enter[LockedValid[LockedAt[Held[NoTransaction[Inactive Frame1]]]]]]].
 destruct(SourceSchedulerQueueActorIdleDecision.complete V hash base gate ds jobs n low high locked who answer stop value LockedValid LockedAt StopGood StopSafe Available)
 as[stopOut[events[checked[stopped[count[choice[StopRun[Reply[AfterStop[Last[CheckedValid[Stable[ReadPhysical[Source Read]]]]]]]]]]]]]].
 assert(CheckedAt:SourceSchedulerQueueActorState.actors V checked who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(returned answer count))).
 { destruct count as[valueRead|];cbn[SourceSchedulerQueueActorIdleDecision.ReadPath returned]in Read|-*;[exact(proj2 Read)|subst checked;exact LockedAt]. }
 assert(CheckedHeld:SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V checked)=SourceSchedulerMutex.Held).
 { unfold SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Held. }
 assert(CheckedTransaction:SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V checked)=None)by(rewrite(proj1(proj2(proj2 Stable)));exact NoTransaction).
 destruct(SourceSchedulerQueueActorIdleExitFramed.complete V hash base gate ds jobs checked who(returned answer count)(sleeping count)CheckedValid CheckedAt CheckedHeld CheckedTransaction)
 as[out[Leave[After[OutAt[OutPhase[Free[OutTransaction Frame3]]]]]]].
 assert(Physical:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out)).
 { eapply SourceSchedulerQueueActorAmbientProjection.append;[eapply SourceSchedulerQueueActorAmbientProjection.history;[exact Enter|exact Before]|].
   eapply SourceSchedulerQueueActorAmbientProjection.append;[exact ReadPhysical|eapply SourceSchedulerQueueActorAmbientProjection.one;[exact Leave|exact CheckedValid]]. }
 assert(Frame2:SourceSchedulerQueueActorPopFrames.Frame V locked checked)by(apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 Stable))).
 assert(Framed:SourceSchedulerQueueActorPopFrames.Frame V s out)by(eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame1|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame2|exact Frame3]]).
 exists locked,checked,out,stopOut,events,stopped,count,choice.
 split;[exact Enter|split;[exact StopRun|split;[exact Reply|split;[exact AfterStop|split;[exact Last|split;[exact Source|split;[exact Read|]]]]]]].
 split;[exact Leave|split;[exact After|split;[exact Physical|split;[exact OutAt|split;[exact OutPhase|split;[exact Free|split;[eapply source_exit;exact Source|exact Framed]]]]]]].
Qed.
End Payload.
End SourceSchedulerQueueActorIdlePathFramed.
Print Assumptions SourceSchedulerQueueActorIdlePathFramed.complete.
