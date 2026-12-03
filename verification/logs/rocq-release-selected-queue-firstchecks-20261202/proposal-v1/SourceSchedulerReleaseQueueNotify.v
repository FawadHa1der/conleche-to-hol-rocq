(** Owner-selected strengthening of SourceSchedulerQueueActorNotifyFrame.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Actual unlock and finite-support notification are selected commands
    in shared execution. Every requested source notification is executed
    and the caller returns to its exact next program. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorTreeTicks
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish SourceSchedulerDeferredTailCaller SourceSchedulerDeferredActions
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceSchedulerMutexFinite SourceDeferredMutexProjection SourceDeferredCriticalStages.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames SourceSchedulerQueueActorTailProgress.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueNotify.
Section Payload.
Context(V:Type)(who:nat).
Theorem notify hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.NotifyOne next)->SourceSchedulerMutexFinite.Good(SourceSchedulerQueueActorTailProgress.mutex V s)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ SourceSchedulerMutexFinite.Good(SourceSchedulerQueueActorTailProgress.mutex V out) /\ SourceSchedulerQueueActorPopFrames.Frame V s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V s).
Proof.
 intros Valid Quiet At Finite.
 assert(Available:exists sharedout,SourceSchedulerDeferredTailCaller.Notify V(SourceSchedulerQueueActorState.shared V s)sharedout).
 { destruct(SourceSchedulerMutexFinite.notify(SourceSchedulerQueueActorTailProgress.mutex V s)Finite)as[[sleeper[result Wake]]|Empty].
   - exists(SourceSchedulerDeferredActions.sync V(SourceSchedulerQueueActorState.shared V s)result);eapply SourceSchedulerDeferredTailCaller.wake;exact Wake.
   - exists(SourceSchedulerQueueActorState.shared V s);apply SourceSchedulerDeferredTailCaller.empty;exact Empty. }
 destruct Available as[sharedout Call];set(out:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V sharedout next)).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorCommands.tail;apply SourceSchedulerDeferredTailCaller.notify;exact Call. }
 assert(Run:SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.more;[exact Step|constructor]).
 destruct(SourceSchedulerReleaseQueueTrace.one V who hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[exact Run|split;[exact After|split;[exact Ready|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact(SourceSchedulerReleaseQueueTrace.finite_history V who hash base gate ds jobs s out Run Valid Quiet Finite)|].
   split;[unfold SourceSchedulerQueueActorPopFrames.Frame,out;cbn[SourceSchedulerQueueActorState.select SourceSchedulerQueueActorState.shared SourceSchedulerDeferredCallerState.shared];apply SourceSchedulerQueueActorPopFrames.routing;destruct Call;reflexivity|].
   assert(Owner:SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V sharedout)))=SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))))).
   { destruct Call as[start sleeper after Wake|start Empty];[|reflexivity].
     unfold SourceSchedulerMutex.wake in Wake;destruct(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V start)))sleeper);try discriminate;injection Wake as Equal;subst after;reflexivity. }
   exact Owner.
Qed.
Theorem notifications hash base gate ds jobs amount next:forall s,
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.notify amount next)->SourceSchedulerMutexFinite.Good(SourceSchedulerQueueActorTailProgress.mutex V s)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ SourceSchedulerMutexFinite.Good(SourceSchedulerQueueActorTailProgress.mutex V out) /\ SourceSchedulerQueueActorPopFrames.Frame V s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V s).
Proof.
 induction amount as[|amount IH];intros s Valid Quiet At Finite.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Quiet|split;[exact At|split;[exact Finite|split;[apply SourceSchedulerQueueActorPopFrames.raw_refl|reflexivity]]]]]].
 - destruct(notify hash base gate ds jobs s(SourceDeferredCallerProgram.notify amount next)Valid Quiet At Finite)as[mid[First[MidValid[MidQuiet[MidAt[MidFinite[Frame1 Owner1]]]]]]].
   destruct(IH mid MidValid MidQuiet MidAt MidFinite)as[out[Rest[After[Ready[OutAt[OutFinite[Frame2 Owner2]]]]]]].
   exists out;split;[eapply SourceSchedulerReleaseQueueTrace.append;[exact First|exact Rest]|split;[exact After|split;[exact Ready|split;[exact OutAt|split;[exact OutFinite|split;[eapply SourceSchedulerQueueActorPopFrames.trans;[exact Frame1|exact Frame2]|rewrite Owner2;exact Owner1]]]]]].
Qed.
End Payload.
End SourceSchedulerReleaseQueueNotify.

Print Assumptions SourceSchedulerReleaseQueueNotify.notifications.
