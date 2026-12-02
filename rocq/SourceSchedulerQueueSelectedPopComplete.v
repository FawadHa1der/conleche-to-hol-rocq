(** Selected-command strengthening for nextReady: preserve the actual
    caller and primitive ticks through popDeferred, without a generic routing step. *)
(** Pop needs the selected caller's own mutex phase and source program
    discipline. Other actors need not satisfy a queue-program mutex grammar;
    in particular this endpoint does not exclude sleeping worker phases.
    Shared reference/caller validity still holds for every actor. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceDeferredTreeModifyOnly SourceSchedulerQueueCriticalComplete
 SourceSchedulerQueueSelectedRead SourceSchedulerReleaseQueueLock SourceSchedulerQueueActorCriticalComplete
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorPaths SourceSchedulerDeferredCallerState
 SourceSchedulerRawDeferredState SourceSchedulerTreeFramedComplete.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames SourceSchedulerQueueSelectedPopCritical.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerQueueSelectedPopComplete.
Theorem critical_typed:SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Held SourceSchedulerQueueCriticalComplete.pop.
Proof.
 apply SourceDeferredCallerLockGrammar.remove;intro answer;destruct answer.
 - apply SourceDeferredCallerLockGrammar.subtract;apply SourceDeferredCallerLockGrammar.unlock;apply SourceDeferredCallerLockGrammar.returned.
 - apply SourceDeferredCallerLockGrammar.unlock;apply SourceDeferredCallerLockGrammar.returned.
Qed.
Section Payload.
Context(V:Type)(who:nat).
Theorem complete hash base gate ds jobs s:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s)->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready SourceDeferredCallerProgram.pop->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out result,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return result) /\ SourceSchedulerQueueActorPopFrames.Frame V s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None.
Proof.
 intros Valid Quiet Only Protocol At Free.
 assert(Phase:SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))).
 { unfold SourceSchedulerQueueActorState.caller in Protocol;rewrite At in Protocol;destruct Protocol as[mode[Typed Phase]].
   inversion Typed;subst;exact Phase. }
 set(next:=fun value=>if value=?0 then SourceDeferredCallerProgram.Return None else SourceDeferredCallerProgram.Lock SourceSchedulerQueueCriticalComplete.pop).
 destruct(SourceSchedulerQueueSelectedRead.complete V who hash base gate ds jobs s next Valid Quiet At)
 as[read[result[ReadRun[ReadValid[ReadQuiet[ReadAt[ReadOthers Stable]]]]]]].
 assert(Frame1:SourceSchedulerQueueActorPopFrames.Frame V s read)by(apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 Stable))).
 unfold next in ReadAt;destruct(result=?0)eqn:Zero.
 - exists read,None;split;[exact ReadRun|split;[exact ReadValid|split;[exact ReadQuiet|split;[exact ReadAt|split;[exact Frame1|]]]]].
   unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Free.
 - assert(ReadProtocol:SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who read)).
   { unfold SourceSchedulerQueueActorState.caller;rewrite ReadAt;exists SourceDeferredCallerLockGrammar.Free;split;[apply SourceDeferredCallerLockGrammar.lock;apply critical_typed|].
     change(SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V read)));unfold SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Phase. }
   assert(ReadFree:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V read))=None).
   { unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Free. }
   pose proof(SourceSchedulerReleaseQueueTrace.only V who hash base gate ds jobs s read ReadRun Valid Quiet Only)as ReadOnly.
   destruct(SourceSchedulerReleaseQueueLock.complete V who hash base gate ds jobs read SourceSchedulerQueueCriticalComplete.pop ReadValid ReadQuiet ReadProtocol ReadAt ReadFree)
   as[locked[LockRun[LockValid[LockQuiet[LockAt[Idle[Own Rest]]]]]]].
   assert(Frame2:SourceSchedulerQueueActorPopFrames.Frame V read locked)by(apply SourceSchedulerQueueActorPopFrames.routing;exact(proj1(proj2 Rest))).
   pose proof(SourceSchedulerReleaseQueueTrace.only V who hash base gate ds jobs read locked LockRun ReadValid ReadQuiet ReadOnly)as LockOnly.
   destruct(SourceSchedulerQueueSelectedPopCritical.popped V who hash base gate ds jobs locked LockValid LockQuiet LockOnly LockAt Idle Own)
   as[out[Critical[After[Ready[OutAt[Frame3 OutFree]]]]]].
   exists out,(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V locked));split.
   + eapply SourceSchedulerReleaseQueueTrace.append;[exact ReadRun|eapply SourceSchedulerReleaseQueueTrace.append;[exact LockRun|exact Critical]].
   + split;[exact After|split;[exact Ready|split;[exact OutAt|]]].
     split;[|exact OutFree].
     eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame1|eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame2|exact Frame3]].
Qed.
End Payload.
End SourceSchedulerQueueSelectedPopComplete.
Print Assumptions SourceSchedulerQueueSelectedPopComplete.complete.
