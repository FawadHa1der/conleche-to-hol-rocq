(** Source unlock and every requested notification have finite executions.
    Notification availability is derived constructively from finite mutex
    support; that support is preserved by the actual caller history. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutexFinite SourceDeferredMutexProjection SourceSchedulerActorQuiet
 SourceSchedulerCountFramedProgress SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredCriticalStages
 SourceDeferredConcurrentRefs SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredProjection
 SourceSchedulerRawDeferredFinish SourceSchedulerDeferredTailCaller SourceSchedulerDeferredActions
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredCallerExecution SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerTailFramedProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)).
Theorem finite_history hash base gate ds jobs s program out next:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s program)(SourceSchedulerDeferredCallerState.Ready V out next)->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerMutexFinite.Good(mutex s)->SourceSchedulerMutexFinite.Good(mutex out).
Proof.
 intros Run Valid Before.
 pose proof(proj1(proj2(SourceSchedulerDeferredCallerExecution.history V who hash base gate ds jobs _ _
 (SourceSchedulerActorQuiet.projection V who hash base gate ds jobs _ _ Run)Valid)))as Physical.
 eapply SourceDeferredMutexProjection.finite;[exact(SourceSchedulerRawDeferredProjection.history V hash base gate ds jobs _ _ Physical Valid)|exact Before].
Qed.
Theorem finite_initialized hash base gate ds jobs program out next:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)program)(SourceSchedulerDeferredCallerState.Ready V out next)->SourceSchedulerMutexFinite.Good(mutex out).
Proof. intro Run;eapply finite_history;[exact Run|apply SourceSchedulerRawDeferredState.initialized|apply SourceSchedulerMutexFinite.initialized]. Qed.
Theorem unlock hash base gate ds jobs s answer next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Unlock next))->
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some who->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=SourceDeferredCriticalStages.Finished answer->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out next) /\
 SourceSchedulerRawDeferredState.transaction V out=None /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Unlock next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Quiet Active Phase.
 pose proof(proj1(proj1(proj2 Valid)))as CtlValid.
 pose proof(SourceSchedulerDeferredLock.writer_owns _ who CtlValid Active)as Held.
 pose proof(proj2(proj2 CtlValid))as Own;rewrite Active in Own.
 assert(Unlock:SourceSchedulerMutex.unlock who(mutex s)=Some(SourceSchedulerMutex.leave(mutex s)who SourceSchedulerMutex.Released)).
 { unfold SourceSchedulerMutex.unlock,mutex;rewrite Own,Held,Nat.eqb_refl;reflexivity. }
 set(final:=SourceSchedulerDeferredLock.mkState(SourceSchedulerMutex.leave(mutex s)who SourceSchedulerMutex.Released)(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))None).
 assert(Finish:SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some final).
 { unfold SourceSchedulerDeferredLock.finish;rewrite Active,Phase,Nat.eqb_refl;change(match SourceSchedulerMutex.unlock who(mutex s)with Some result=>Some(SourceSchedulerDeferredLock.mkState result(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))None)|None=>None end=Some final);rewrite Unlock;reflexivity. }
 set(out:=SourceSchedulerRawDeferredState.mkState V(SourceSchedulerRawDeferredState.routing V s)(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s)))None).
 assert(Call:SourceSchedulerRawDeferredFinish.finish V who s=Some out)by(unfold SourceSchedulerRawDeferredFinish.finish;rewrite Finish;reflexivity).
 pose proof(SourceSchedulerDeferredTailCaller.unlock V who s next out Call)as Step.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Unlock next))(SourceSchedulerDeferredCallerState.Ready V out next)).
 { eapply SourceSchedulerActorQuiet.more;[eapply SourceSchedulerDeferredCallerSteps.tail;exact Step|split;intros _;reflexivity|constructor]. }
 exists out;split;[exact(proj1(SourceSchedulerDeferredTailCaller.one V who hash base gate ds jobs _ _ _ _ _ Valid Step))|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[reflexivity|exact Run]]].
Qed.
Theorem notify hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.NotifyOne next))->
 SourceSchedulerMutexFinite.Good(mutex s)->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out next) /\
 SourceSchedulerMutexFinite.Good(mutex out) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.NotifyOne next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Quiet Finite.
 assert(Available:exists out,SourceSchedulerDeferredTailCaller.Notify V s out /\
 SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.NotifyOne next))(SourceSchedulerDeferredCallerState.Ready V out next)).
 { destruct(SourceSchedulerMutexFinite.notify(mutex s)Finite)as[[sleeper[result Wake]]|Empty].
   - exists(SourceSchedulerDeferredActions.sync V s result);split;[eapply SourceSchedulerDeferredTailCaller.wake;exact Wake|split;intros _;reflexivity].
   - exists s;split;[apply SourceSchedulerDeferredTailCaller.empty;exact Empty|split;intros _;reflexivity]. }
 destruct Available as[out[Call Frame]].
 pose proof(SourceSchedulerDeferredTailCaller.notify V who s next out Call)as Step.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.NotifyOne next))(SourceSchedulerDeferredCallerState.Ready V out next)).
 { eapply SourceSchedulerActorQuiet.more;[eapply SourceSchedulerDeferredCallerSteps.tail;exact Step|exact Frame|constructor]. }
 exists out;split;[exact(proj1(SourceSchedulerDeferredTailCaller.one V who hash base gate ds jobs _ _ _ _ _ Valid Step))|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[eapply finite_history;[exact Run|exact Valid|exact Finite]|exact Run]]].
Qed.
Theorem notifications hash base gate ds jobs amount next:forall s,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.notify amount next))->
 SourceSchedulerMutexFinite.Good(mutex s)->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out next) /\
 SourceSchedulerMutexFinite.Good(mutex out) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.notify amount next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 induction amount as[|amount IH];intros s Valid Quiet Finite.
 - exists s;split;[exact Valid|split;[exact Quiet|split;[exact Finite|constructor]]].
 - destruct(notify hash base gate ds jobs s(SourceDeferredCallerProgram.notify amount next)Valid Quiet Finite)as[mid[MidValid[MidQuiet[MidFinite First]]]].
   destruct(IH mid MidValid MidQuiet MidFinite)as[out[After[Ready[LastFinite Rest]]]].
   exists out;split;[exact After|split;[exact Ready|split;[exact LastFinite|eapply SourceSchedulerCountFramedProgress.append;[exact First|exact Rest]]]].
Qed.
End Payload.
End SourceSchedulerTailFramedProgress.
Print Assumptions SourceSchedulerTailFramedProgress.unlock.
Print Assumptions SourceSchedulerTailFramedProgress.notifications.
