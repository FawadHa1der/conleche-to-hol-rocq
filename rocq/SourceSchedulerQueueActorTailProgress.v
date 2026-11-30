(** Actual unlock and finite-support notification are selected commands
    in shared execution. Every requested source notification is executed
    and the caller returns to its exact next program. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorTreeTicks
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish SourceSchedulerDeferredTailCaller SourceSchedulerDeferredActions
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceSchedulerMutexFinite SourceDeferredMutexProjection SourceDeferredCriticalStages.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTailProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex s:=SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s).
Theorem finite_history hash base gate ds jobs s out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerMutexFinite.Good(mutex s)->SourceSchedulerMutexFinite.Good(mutex out).
Proof. intros Run Valid Quiet Finite;eapply SourceDeferredMutexProjection.finite;[exact(SourceSchedulerQueueActorPhysicalHistory.history V hash base gate ds jobs s out Run Valid Quiet)|exact Finite]. Qed.
Theorem unlock hash base gate ds jobs s answer next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Unlock next)->
 SourceSchedulerDeferredLock.active(SourceSchedulerQueueActorTreeTicks.stage V s)=Some who->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceSchedulerQueueActorTreeTicks.stage V s))=SourceDeferredCriticalStages.Finished answer->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=None.
Proof.
 intros Valid Quiet At Active Phase;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 pose proof(proj1(proj1(proj2 Shared)))as CtlValid;change(SourceSchedulerDeferredLock.Valid(SourceSchedulerQueueActorTreeTicks.stage V s))in CtlValid.
 pose proof(SourceSchedulerDeferredLock.writer_owns _ who CtlValid Active)as Held.
 pose proof(proj2(proj2 CtlValid))as Own;rewrite Active in Own.
 assert(Unlock:SourceSchedulerMutex.unlock who(mutex s)=Some(SourceSchedulerMutex.leave(mutex s)who SourceSchedulerMutex.Released)).
 { unfold SourceSchedulerMutex.unlock,mutex;rewrite Own,Held,Nat.eqb_refl;reflexivity. }
 set(final:=SourceSchedulerDeferredLock.mkState(SourceSchedulerMutex.leave(mutex s)who SourceSchedulerMutex.Released)(SourceSchedulerDeferredLock.queue(SourceSchedulerQueueActorTreeTicks.stage V s))None).
 assert(Finish:SourceSchedulerDeferredLock.finish who(SourceSchedulerQueueActorTreeTicks.stage V s)=Some final).
 { unfold SourceSchedulerDeferredLock.finish;rewrite Active,Phase,Nat.eqb_refl;
   change(match SourceSchedulerMutex.unlock who(mutex s)with Some result=>Some(SourceSchedulerDeferredLock.mkState result(SourceSchedulerDeferredLock.queue(SourceSchedulerQueueActorTreeTicks.stage V s))None)|None=>None end=Some final);rewrite Unlock;reflexivity. }
 set(sharedout:=SourceSchedulerRawDeferredState.mkState V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerQueueActorExecution.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerQueueActorExecution.raw V s)))None).
 unfold SourceSchedulerQueueActorTreeTicks.stage,SourceSchedulerQueueActorExecution.raw in Finish.
 assert(Call:SourceSchedulerRawDeferredFinish.finish V who(SourceSchedulerQueueActorState.shared V s)=Some sharedout)by(unfold SourceSchedulerRawDeferredFinish.finish;rewrite Finish;reflexivity).
 set(out:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V sharedout next)).
 assert(Step:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out).
 { apply SourceSchedulerQueueActorExecution.command;unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorCommands.tail;apply SourceSchedulerDeferredTailCaller.unlock;exact Call. }
 destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[eapply SourceSchedulerQueueActorExecution.more;[exact Step|constructor]|split;[exact After|split;[exact Ready|split;[unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity|reflexivity]]]].
Qed.
Theorem notify hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.NotifyOne next)->SourceSchedulerMutexFinite.Good(mutex s)->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ SourceSchedulerMutexFinite.Good(mutex out).
Proof.
 intros Valid Quiet At Finite.
 assert(Available:exists sharedout,SourceSchedulerDeferredTailCaller.Notify V(SourceSchedulerQueueActorState.shared V s)sharedout).
 { destruct(SourceSchedulerMutexFinite.notify(mutex s)Finite)as[[sleeper[result Wake]]|Empty].
   - exists(SourceSchedulerDeferredActions.sync V(SourceSchedulerQueueActorState.shared V s)result);eapply SourceSchedulerDeferredTailCaller.wake;exact Wake.
   - exists(SourceSchedulerQueueActorState.shared V s);apply SourceSchedulerDeferredTailCaller.empty;exact Empty. }
 destruct Available as[sharedout Call];set(out:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V sharedout next)).
 assert(Step:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out).
 { apply SourceSchedulerQueueActorExecution.command;unfold SourceSchedulerQueueActorState.caller;rewrite At;eapply SourceSchedulerQueueActorCommands.tail;apply SourceSchedulerDeferredTailCaller.notify;exact Call. }
 assert(Run:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out)by(eapply SourceSchedulerQueueActorExecution.more;[exact Step|constructor]).
 destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[exact Run|split;[exact After|split;[exact Ready|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - exact(finite_history hash base gate ds jobs s out Run Valid Quiet Finite).
Qed.
Theorem notifications hash base gate ds jobs amount next:forall s,
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.notify amount next)->SourceSchedulerMutexFinite.Good(mutex s)->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\ SourceSchedulerMutexFinite.Good(mutex out).
Proof.
 induction amount as[|amount IH];intros s Valid Quiet At Finite.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Quiet|split;[exact At|exact Finite]]]].
 - destruct(notify hash base gate ds jobs s(SourceDeferredCallerProgram.notify amount next)Valid Quiet At Finite)as[mid[First[MidValid[MidQuiet[MidAt MidFinite]]]]].
   destruct(IH mid MidValid MidQuiet MidAt MidFinite)as[out[Rest[After[Ready[OutAt OutFinite]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorPaths.append;[exact First|exact Rest]|split;[exact After|split;[exact Ready|split;assumption]]].
Qed.
End Payload.
End SourceSchedulerQueueActorTailProgress.
Print Assumptions SourceSchedulerQueueActorTailProgress.unlock.
Print Assumptions SourceSchedulerQueueActorTailProgress.notifications.
