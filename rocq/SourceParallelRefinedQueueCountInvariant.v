(** Additive source-only proposal; ordinary compilation and kernel checking
    are pending. The authoritative task relation distinguishes protected
    held readers from ordinary queue callers. Concrete actor frames include
    the OUTER stop reply separately from the deferred-count reply.
    The frozen sixteen-rule machine is unchanged. No native recurrence,
    notification provider, fairness or completed worker endpoint is claimed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelInstallBody
 SourceTreeCore SourceSchedulerQueueActorCountTicks
 SourceParallelWorkerRefinedFoundation SourceParallelRefinedQueueCore
 SourceParallelWorkerClaimMachine SourceParallelWorkerQueueMutexAvailability
 SourceParallelWorkerWaitEntryPhases SourceParallelHeldEntryRuntime
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorHeldReadValue
 SourceSchedulerQueueActorHeldReadInterference SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCallerProtocol
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorActiveProtocol
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorIdleRead
 SourceSchedulerQueueActorPaths SourceSchedulerCountReadCaller SourceDeferredCallerProgram
 SourceSchedulerIdleMutexActions SourceSchedulerIdleMutexFacts SourceSchedulerMutex
 SourceSchedulerMutexCallerFrames SourceSchedulerMutexFinite SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceSchedulerDeferredActions SourceSchedulerDeferredLock
 SourceDeferredConcurrentRefs SourceDeferredCriticalStages SourceDeferredTreeModifyOnly
 SourceDeferredMutexProjection SourceDeferredRawFrames SourceDeferredCountAwait
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceParallelRefinedQueueCountInvariant.
Module R:=SourceParallelWorkerRefinedFoundation.
Module RC:=SourceParallelRefinedQueueCore.
Module W:=SourceParallelWorkerClaimMachine.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module HE:=SourceParallelHeldEntryRuntime.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module V:=SourceSchedulerQueueActorHeldReadValue.
Module I:=SourceSchedulerQueueActorHeldReadInterference.
Module CP:=SourceSchedulerQueueActorCallerProtocol.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module AP:=SourceSchedulerQueueActorActiveProtocol.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module IR:=SourceSchedulerQueueActorIdleRead.
Module IA:=SourceSchedulerIdleMutexActions.
Module MF:=SourceSchedulerIdleMutexFacts.
Module Raw:=SourceSchedulerRawDeferredState.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module M:=SourceSchedulerMutex.
Module T:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module DP:=SourceDeferredCallerProgram.
Module TO:=SourceDeferredTreeModifyOnly.
Module FM:=SourceSchedulerMutexFinite.
Definition Packet:=R.Packet.
Definition Returned(s:R.State)actor:=exists answer,
 Q.actors Packet(R.queue s)actor=Q.Ready(DP.Return answer).
Definition Free(s:R.State)actor:=M.threads(R.mutex s)actor=M.Idle \/ M.threads(R.mutex s)actor=M.Released.
Definition Inactive(s:R.State):=K.active(N.control(X.raw Packet(R.queue s)))=None /\
 Raw.transaction Packet(Q.shared Packet(R.queue s))=None.
Definition Protected(s:R.State)actor:=M.threads(R.mutex s)actor=M.Held /\ Inactive s.
Definition FalseStop(s:R.State)actor:=T.threads(R.ref s)actor=T.Returned(inl false).
Definition HeldRead(s:R.State)actor phase:=
 Q.actors Packet(R.queue s)actor=L.wanted phase /\ Protected s actor /\
 V.Coherent Packet actor(L.mkState Packet(R.queue s)phase) /\
 I.Retained Packet actor(L.mkState Packet(R.queue s)phase) /\ FalseStop s actor.
Definition IdleFit(s:R.State)actor pc:=match pc with
 |R.LockBegin=>Returned s actor /\ Free s actor
 |R.LockPending=>Returned s actor /\ M.threads(R.mutex s)actor=M.Acquiring
 |R.LockedStopBegin|R.LockedStopPending|R.UnlockBegin=>Returned s actor /\ Protected s actor
 |R.HeldCount phase=>HeldRead s actor phase
 |R.Sleeping=>Returned s actor /\ M.threads(R.mutex s)actor=M.Sleeping
 |R.Reacquiring=>Returned s actor /\ M.threads(R.mutex s)actor=M.Reacquiring end.
Definition PCFit(s:R.State)actor pc:=match pc with
 |R.Legacy(W.PopRunning _ _ _)=>CP.Valid Packet actor(R.queue s)
 |R.Legacy _=>Returned s actor /\ Free s actor
 |R.Idle _ _ _ idle=>IdleFit s actor idle end.
Definition TaskFit(s:R.State)actor:=match R.tasks s actor with
 |None=>Returned s actor /\ Free s actor|Some task=>PCFit s actor(R.taskPC task)end.
Definition Core hash base gate ds jobs(s:R.State):=
 Q.Valid Packet hash base gate ds jobs(R.queue s) /\ Q.Quiet Packet(R.queue s) /\
 TO.Only(X.raw Packet(R.queue s)) /\ FM.Good(R.mutex s).
Definition Invariant hash base gate ds jobs(s:R.State):=
 Core hash base gate ds jobs s /\ forall actor,TaskFit s actor.

Lemma task_at s actor task:R.tasks s actor=Some task->TaskFit s actor->PCFit s actor(R.taskPC task).
Proof. intros At Fit;unfold TaskFit in Fit;rewrite At in Fit;exact Fit. Qed.
Lemma updated_fit s actor task runtime:
 PCFit(R.updated s actor task runtime)actor(R.taskPC task)->TaskFit(R.updated s actor task runtime)actor.
Proof. intro Fit;unfold TaskFit;rewrite R.updated_same;exact Fit. Qed.
Lemma local_cases s actor:TaskFit s actor->Returned s actor \/
 CP.Valid Packet actor(R.queue s) \/ exists phase,HeldRead s actor phase.
Proof.
 unfold TaskFit;destruct(R.tasks s actor)as[[birth pc]|];intro Before.
 - cbn[R.taskPC]in Before;destruct pc as[old|timing low high idle].
   + destruct old;cbn[PCFit]in Before;try(left;exact(proj1 Before));right;left;exact Before.
   + destruct idle;cbn[PCFit IdleFit]in Before;try(left;exact(proj1 Before));right;right;eexists;exact Before.
 - left;exact(proj1 Before).
Qed.
Lemma mutex_valid hash base gate ds jobs s:Invariant hash base gate ds jobs s->M.Valid(R.mutex s).
Proof.
 intro Before;pose proof(Q.shared_valid Packet hash base gate ds jobs(R.queue s)(proj1(proj1 Before)))as Shared.
 exact(proj1(proj1(proj1(proj2 Shared)))).
Qed.
Theorem held_owner hash base gate ds jobs s actor:
 Invariant hash base gate ds jobs s->Protected s actor->M.owner(R.mutex s)=Some actor.
Proof. intros Before[Held Rest];exact(proj2(mutex_valid hash base gate ds jobs s Before actor)Held). Qed.
Theorem held_unique hash base gate ds jobs s first second:
 Invariant hash base gate ds jobs s->Protected s first->Protected s second->first=second.
Proof.
 intros Before First Second;pose proof(held_owner hash base gate ds jobs s first Before First).
 pose proof(held_owner hash base gate ds jobs s second Before Second);congruence.
Qed.
Lemma held_invariant hash base gate ds jobs s actor phase:
 Invariant hash base gate ds jobs s->HeldRead s actor phase->
 L.Invariant Packet actor hash base gate ds jobs(L.mkState Packet(R.queue s)phase).
Proof.
 intros[CoreNow All][At[Protect[Coherent[Reply Stop]]]].
 destruct Protect as[Held[Active NoTxn]].
 split;[exact(proj1 CoreNow)|split;[exact(proj1(proj2 CoreNow))|split;[exact Held|split;[exact NoTxn|split;[exact At|]]]]].
 intros observer Different Busy;destruct(local_cases s observer(All observer))as[[answer ReturnedLocal]|[Ordinary|[other Read]]].
 - cbn[L.runtime]in Busy;rewrite ReturnedLocal in Busy;contradiction.
 - exact Ordinary.
 - assert(Equal:observer=actor).
   { eapply held_unique;[split;[exact CoreNow|exact All]|exact(proj1(proj2 Read))|split;[exact Held|split;assumption]]. }
   contradiction.
Qed.
Theorem selected_read hash base gate ds jobs s actor birth timing low high phase:
 Invariant hash base gate ds jobs s->
 R.tasks s actor=Some(R.task birth(R.Idle timing low high(R.HeldCount phase)))->
 L.Invariant Packet actor hash base gate ds jobs(L.mkState Packet(R.queue s)phase) /\
 V.Coherent Packet actor(L.mkState Packet(R.queue s)phase) /\
 I.Retained Packet actor(L.mkState Packet(R.queue s)phase) /\ FalseStop s actor.
Proof.
 intros Before At;pose proof(task_at s actor _ At(proj2 Before actor))as Fit.
 change(HeldRead s actor phase)in Fit;split;[eapply held_invariant;[exact Before|exact Fit]|exact(proj2(proj2 Fit))].
Qed.
Lemma active_when_returned_owner hash base gate ds jobs s actor:
 Invariant hash base gate ds jobs s->Protected s actor->Returned s actor->AP.Valid Packet(R.queue s).
Proof.
 intros Before Own[answer ReturnedLocal]observer Busy.
 destruct(local_cases s observer(proj2 Before observer))as[[value Done]|[Ordinary|[phase Read]]].
 - rewrite Done in Busy;contradiction.
 - exact Ordinary.
 - assert(Equal:observer=actor)by(eapply held_unique;[exact Before|exact(proj1(proj2 Read))|exact Own]).
   subst observer;rewrite ReturnedLocal in Busy;contradiction.
Qed.
Theorem locked_ambient hash base gate ds jobs s actor birth timing low high pc:
 Invariant hash base gate ds jobs s->R.tasks s actor=Some(R.task birth(R.Idle timing low high pc))->
 (pc=R.LockedStopBegin \/ pc=R.LockedStopPending \/ pc=R.UnlockBegin)->
 AM.Valid Packet hash base gate ds jobs(R.queue s).
Proof.
 intros Before At Kind;pose proof(task_at s actor _ At(proj2 Before actor))as Fit.
 assert(Resources:Returned s actor /\ Protected s actor).
 { destruct Kind as [Equal | [Equal | Equal]]; subst pc; exact Fit. }
 destruct(proj1 Before)as[Good[Quiet[Only Finite]]];split;[exact Good|split;[exact Quiet|split]].
 - eapply active_when_returned_owner;[exact Before|exact(proj2 Resources)|exact(proj1 Resources)].
 - split;assumption.
Qed.

(** Concrete field equalities, not new execution constructors. The stronger
    frame carries count value/reply and the separate outer stop thread. *)
Definition BasicFrame(before after:R.State)actor:=
 Q.actors Packet(R.queue after)actor=Q.actors Packet(R.queue before)actor /\
 M.threads(R.mutex after)actor=M.threads(R.mutex before)actor /\
 K.active(N.control(X.raw Packet(R.queue after)))=K.active(N.control(X.raw Packet(R.queue before))) /\
 Raw.transaction Packet(Q.shared Packet(R.queue after))=Raw.transaction Packet(Q.shared Packet(R.queue before)).
Definition ActorFrame(before after:R.State)actor:=BasicFrame before after actor /\
 V.value Packet(R.queue after)=V.value Packet(R.queue before) /\
 T.threads(L.ref Packet(R.queue after))actor=T.threads(L.ref Packet(R.queue before))actor /\
 T.threads(R.ref after)actor=T.threads(R.ref before)actor.
Lemma returned_frame before after actor:BasicFrame before after actor->Returned before actor->Returned after actor.
Proof. intros[Local Rest][answer At];exists answer;rewrite Local;exact At. Qed.
Lemma free_frame before after actor:BasicFrame before after actor->Free before actor->Free after actor.
Proof. intros[Local[Phase Rest]]Before;unfold Free;rewrite Phase;exact Before. Qed.
Lemma protected_frame before after actor:BasicFrame before after actor->Protected before actor->Protected after actor.
Proof.
 intros[Local[Phase[Active Transaction]]][Held[NoneActive NoTxn]].
 split;[rewrite Phase;exact Held|split;[rewrite Active;exact NoneActive|rewrite Transaction;exact NoTxn]].
Qed.
Lemma protocol_frame before after actor:BasicFrame before after actor->
 CP.Valid Packet actor(R.queue before)->CP.Valid Packet actor(R.queue after).
Proof.
 intros[Local[Phase Rest]]Before.
 assert(Caller:Q.caller Packet actor(R.queue after)=
  Q.rebase Packet(Q.caller Packet actor(R.queue before))(Q.shared Packet(R.queue after))).
 { unfold Q.caller,Q.rebase;rewrite Local,Q.local_at;reflexivity. }
 unfold CP.Valid;rewrite Caller;apply MP.rebase;[rewrite Q.shared_caller;exact Phase|exact Before].
Qed.
Lemma held_frame before after actor phase:ActorFrame before after actor->HeldRead before actor phase->HeldRead after actor phase.
Proof.
 intros[Basic[Value[Count Stop]]][Local[Own[Coherent[Reply FalseReply]]]].
 split;[rewrite(proj1 Basic);exact Local|split;[eapply protected_frame;[exact Basic|exact Own]|split]].
 - destruct phase;cbn[V.Coherent L.phase L.runtime]in Coherent|-*;try exact I;
   try solve[rewrite Value;exact Coherent].
   intros answer Retained;rewrite Count in Retained;rewrite Value;exact(Coherent answer Retained).
 - split.
   + destruct phase;cbn[I.Retained L.phase L.runtime]in Reply|-*;try exact I;rewrite Count;exact Reply.
   + unfold FalseStop;rewrite Stop;exact FalseReply.
Qed.
Lemma pcfit_transport before after actor pc:BasicFrame before after actor->
 (forall phase,HeldRead before actor phase->HeldRead after actor phase)->PCFit before actor pc->PCFit after actor pc.
Proof.
 intros Basic Read Before;destruct pc as[old|timing low high idle].
 - destruct old;cbn[PCFit]in Before|-*;
   try solve[split;[eapply returned_frame;[exact Basic|exact(proj1 Before)]|eapply free_frame;[exact Basic|exact(proj2 Before)]]].
   eapply protocol_frame;[exact Basic|exact Before].
 - destruct idle;cbn[PCFit IdleFit]in Before|-*;
   try solve[split;[eapply returned_frame;[exact Basic|exact(proj1 Before)]|eapply free_frame;[exact Basic|exact(proj2 Before)]]];
   try solve[split;[eapply returned_frame;[exact Basic|exact(proj1 Before)]|eapply protected_frame;[exact Basic|exact(proj2 Before)]]];
   try solve[split;[eapply returned_frame;[exact Basic|exact(proj1 Before)]|rewrite(proj1(proj2 Basic));exact(proj2 Before)]].
   apply Read;exact Before.
Qed.
Lemma task_transport before after actor:R.tasks after actor=R.tasks before actor->BasicFrame before after actor->
 (forall phase,HeldRead before actor phase->HeldRead after actor phase)->TaskFit before actor->TaskFit after actor.
Proof.
 intros Tasks Basic Read;unfold TaskFit;rewrite Tasks;destruct(R.tasks before actor)as[task|];intro Before.
 - eapply pcfit_transport;[exact Basic|exact Read|exact Before].
 - split;[eapply returned_frame;[exact Basic|exact(proj1 Before)]|eapply free_frame;[exact Basic|exact(proj2 Before)]].
Qed.
Lemma task_frame before after actor:R.tasks after actor=R.tasks before actor->ActorFrame before after actor->
 TaskFit before actor->TaskFit after actor.
Proof.
 intros Tasks Frame Before;eapply task_transport;[exact Tasks|exact(proj1 Frame)| |exact Before].
 intro phase;eapply held_frame;exact Frame.
Qed.

Lemma raw_same_frame before after actor:
 Q.actors Packet(R.queue after)actor=Q.actors Packet(R.queue before)actor->
 X.raw Packet(R.queue after)=X.raw Packet(R.queue before)->
 Raw.transaction Packet(Q.shared Packet(R.queue after))=Raw.transaction Packet(Q.shared Packet(R.queue before))->
 T.threads(R.ref after)actor=T.threads(R.ref before)actor->ActorFrame before after actor.
Proof.
 intros Local RawSame Transaction Stop.
 assert(Mutex:R.mutex after=R.mutex before).
 { change(K.mutex(N.control(X.raw Packet(R.queue after)))=K.mutex(N.control(X.raw Packet(R.queue before))));rewrite RawSame;reflexivity. }
 split;[split;[exact Local|split;[rewrite Mutex;reflexivity|split;[rewrite RawSame;reflexivity|exact Transaction]]]|split].
 - unfold V.value,SourceSchedulerQueueActorCountTicks.value;rewrite RawSame;reflexivity.
 - split;[change(T.threads(N.count_ref(X.raw Packet(R.queue after)))actor=T.threads(N.count_ref(X.raw Packet(R.queue before)))actor);rewrite RawSame;reflexivity|exact Stop].
Qed.
Lemma queue_frame before after actor:R.queue after=R.queue before->
 T.threads(R.ref after)actor=T.threads(R.ref before)actor->ActorFrame before after actor.
Proof. intros Queue Stop;eapply raw_same_frame;[rewrite Queue;reflexivity|rewrite Queue;reflexivity|rewrite Queue;reflexivity|exact Stop]. Qed.
Lemma common_frame before after actor:R.common after=R.common before->ActorFrame before after actor.
Proof.
 destruct before as[common tasks origins drain main],after as[next workers ledger ref phase];cbn[R.common];intro Same;subst next.
 repeat split;reflexivity.
Qed.
Lemma mutex_frame before after actor mutex:
 R.queue after=IM.apply_mutex Packet(R.queue before)mutex->
 M.threads mutex actor=M.threads(R.mutex before)actor->
 T.threads(R.ref after)actor=T.threads(R.ref before)actor->ActorFrame before after actor.
Proof.
 intros Queue Phase Stop.
 assert(Mutex:R.mutex after=mutex).
 { change(L.mutex Packet(R.queue after)=mutex);rewrite Queue;reflexivity. }
 unfold ActorFrame,BasicFrame;rewrite Queue,Mutex;repeat split;try reflexivity;assumption.
Qed.
Lemma entry_frame before after selected observer:
 R.queue after=IR.enter Packet selected(R.queue before)->observer<>selected->
 T.threads(R.ref after)observer=T.threads(R.ref before)observer->ActorFrame before after observer.
Proof.
 intros Queue Different Stop;apply raw_same_frame.
 - rewrite Queue;apply IR.other_local;exact Different.
 - rewrite Queue;reflexivity.
 - rewrite Queue;reflexivity.
 - exact Stop.
Qed.
Lemma resume_frame before after selected observer value:
 R.queue after=L.resumed Packet selected(R.queue before)value->observer<>selected->
 T.threads(R.ref after)observer=T.threads(R.ref before)observer->ActorFrame before after observer.
Proof.
 intros Queue Different Stop;apply raw_same_frame.
 - rewrite Queue;unfold L.resumed;apply SourceSchedulerQueueActorPaths.other;exact Different.
 - rewrite Queue;reflexivity.
 - rewrite Queue;reflexivity.
 - exact Stop.
Qed.
Lemma nonpending_fields selected before after:
 L.Step Packet selected before after->L.phase Packet before<>L.PendingRead->
 K.active(N.control(X.raw Packet(L.runtime Packet after)))=K.active(N.control(X.raw Packet(L.runtime Packet before))) /\
 V.value Packet(L.runtime Packet after)=V.value Packet(L.runtime Packet before) /\
 forall observer,observer<>selected->
 T.threads(L.ref Packet(L.runtime Packet after))observer=T.threads(L.ref Packet(L.runtime Packet before))observer.
Proof.
 intro Run;destruct Run as[q At|q raw At Invoke|q caller raw event out At Tick Observe|q value At Reply|q value At];intro NotPending.
 - split;[reflexivity|split;[reflexivity|intros;reflexivity]].
 - split;[reflexivity|split;[reflexivity|]].
   intros observer Different;change(T.threads raw observer=T.threads(L.ref Packet q)observer).
   exact(SourceTypedRefThreadFrames.invoke_other nat unit(L.ref Packet q)selected H.Get raw Invoke observer Different).
 - exfalso;apply NotPending;reflexivity.
 - exfalso;apply NotPending;reflexivity.
 - split;[reflexivity|split;[reflexivity|intros;reflexivity]].
Qed.
Lemma local_read_frame before after selected observer pc out:
 L.Step Packet selected(L.mkState Packet(R.queue before)pc)out->pc<>L.PendingRead->
 R.queue after=L.runtime Packet out->observer<>selected->
 T.threads(R.ref after)observer=T.threads(R.ref before)observer->ActorFrame before after observer.
Proof.
 intros Read NotPending Queue Different Stop.
 destruct(L.stable Packet selected _ _ Read)as[Mutex[Route[Transaction Tree]]].
 destruct(nonpending_fields selected _ _ Read NotPending)as[Active[Value Count]].
 split;[split|split].
 - rewrite Queue;exact(L.other_local Packet selected _ _ Read observer Different).
 - split.
   + change(M.threads(L.mutex Packet(R.queue after))observer=M.threads(L.mutex Packet(R.queue before))observer).
     rewrite Queue;unfold L.mutex;rewrite Mutex;reflexivity.
   + split;rewrite Queue;assumption.
 - rewrite Queue;exact Value.
 - split;[rewrite Queue;exact(Count observer Different)|exact Stop].
Qed.
Lemma selected_held_after hash base gate ds jobs before after selected phase:
 R.queue after=L.runtime Packet before->
 L.Invariant Packet selected hash base gate ds jobs before->
 L.phase Packet before=phase->V.Coherent Packet selected before->I.Retained Packet selected before->
 FalseStop after selected->HeldRead after selected phase.
Proof.
 intros Queue Good Phase Coherent Reply Stop;destruct before as[q pc];cbn[L.runtime L.phase]in Queue,Phase;subst pc.
 pose proof Good as Whole;destruct Good as[Valid[Quiet[Held[NoTxn[Local Others]]]]].
 split;[rewrite Queue;exact Local|split].
 - split;[change(M.threads(L.mutex Packet(R.queue after))selected=M.Held);rewrite Queue;exact Held|split].
   + rewrite Queue;exact(L.inactive Packet selected hash base gate ds jobs(L.mkState Packet q phase)Whole).
   + rewrite Queue;exact NoTxn.
 - rewrite Queue;split;[exact Coherent|split;assumption].
Qed.
Lemma count_basic_frame s actor raw event next:
 N.observe_count(X.raw Packet(R.queue s))raw event=Some next->
 BasicFrame s(R.common_changed s(R.queue_common s(X.refresh Packet(R.queue s)next)))actor.
Proof.
 intro Observe;split;[reflexivity|split].
 - change(M.threads(K.mutex(N.control next))actor=M.threads(K.mutex(N.control(X.raw Packet(R.queue s))))actor).
   rewrite(SourceDeferredMutexProjection.count_observed _ raw event next Observe);reflexivity.
 - split;[exact(SourceDeferredRawFrames.count_observed _ raw event next Observe)|reflexivity].
Qed.
Lemma count_held_after hash base gate ds jobs s reader phase ticker raw event next:
 Invariant hash base gate ds jobs s->HeldRead s reader phase->
 T.tick ticker(L.ref Packet(R.queue s))=Some(raw,event)->
 N.observe_count(X.raw Packet(R.queue s))raw event=Some next->
 HeldRead(R.common_changed s(R.queue_common s(X.refresh Packet(R.queue s)next)))reader phase.
Proof.
 intros Before Held Tick Observe.
 destruct(I.held_refresh Packet hash base gate ds jobs reader(R.queue s)phase ticker raw event next
  (held_invariant hash base gate ds jobs s reader phase Before Held)
  (proj1(proj2(proj2 Held)))(proj1(proj2(proj2(proj2 Held))))Tick Observe)
 as[After[Coherent[Reply[Value Control]]]].
 refine (selected_held_after hash base gate ds jobs _ _ _ _ _ After
   eq_refl Coherent Reply _).
 - reflexivity.
 - exact(proj2(proj2(proj2(proj2 Held)))).
Qed.

Lemma updated_preserved hash base gate ds jobs s actor task runtime:
 R.Step s actor(R.updated s actor task runtime)->Invariant hash base gate ds jobs s->
 PCFit(R.updated s actor task runtime)actor(R.taskPC task)->
 (forall observer,observer<>actor->ActorFrame s(R.updated s actor task runtime)observer)->
 Invariant hash base gate ds jobs(R.updated s actor task runtime).
Proof.
 intros Actual Before Own Frame;split.
 - exact(RC.preserved_step hash base gate ds jobs _ _ _ Actual(proj1 Before)).
 - intro observer;destruct(Nat.eq_dec observer actor)as[Same|Different].
   + subst observer;apply updated_fit;exact Own.
   + eapply task_frame;[apply R.updated_other;exact Different|exact(Frame observer Different)|exact(proj2 Before observer)].
Qed.
Lemma acquired_protected hash base gate ds jobs before after actor acquired:
 Q.Valid Packet hash base gate ds jobs(R.queue before)->M.acquire actor(R.mutex before)=Some acquired->
 R.queue after=IM.apply_mutex Packet(R.queue before)acquired->Protected after actor.
Proof.
 intros Good Acquire Queue.
 destruct(I.acquired_resources Packet hash base gate ds jobs(R.queue before)actor acquired Good Acquire)
 as[FreeBefore[Owner[Held[ActiveBefore[TxnBefore[ActiveAfter TxnAfter]]]]]].
 split.
 - change(M.threads(L.mutex Packet(R.queue after))actor=M.Held);rewrite Queue;exact Held.
 - split;rewrite Queue;assumption.
Qed.
Lemma count_preserved hash base gate ds jobs s ticker raw event next:
 Invariant hash base gate ds jobs s->T.tick ticker(L.ref Packet(R.queue s))=Some(raw,event)->
 N.observe_count(X.raw Packet(R.queue s))raw event=Some next->
 Invariant hash base gate ds jobs(R.common_changed s(R.queue_common s(X.refresh Packet(R.queue s)next))).
Proof.
 intros Before Tick Observe;split.
 - eapply RC.physical;[eapply X.count_tick;[exact Tick|exact Observe]|exact(proj1 Before)].
 - intro observer;eapply task_transport with (before:=s);[reflexivity|exact(count_basic_frame s observer raw event next Observe)| |exact(proj2 Before observer)].
   intros phase Read;eapply count_held_after;[exact Before|exact Read|exact Tick|exact Observe].
Qed.

Theorem preserved_step hash base gate ds jobs before actor after:
 R.Step before actor after->Invariant hash base gate ds jobs before->Invariant hash base gate ds jobs after.
Proof.
 intro Run;pose proof Run as Actual;destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At ReturnedLocal Request
 |s actor birth timing low high previous acquired At ReturnedLocal Acquire
 |s actor birth timing low high raw At Invoke
 |s actor task raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor task raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At ReturnedLocal FalseReply Count InactiveNow Wait
 |s actor birth timing low high value At Nonzero ReturnedLocal FalseReply Count
 |s actor birth timing low high previous released At ReturnedLocal InactiveNow Unlock
 |s actor birth timing low high previous acquired At ReturnedLocal Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];intro Before.
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + exact(task_at s actor _ At(proj2 Before actor)).
   + intros observer Different;apply common_frame;reflexivity.
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + split;[exists previous;exact ReturnedLocal|exact(proj2(MF.requested actor(R.mutex s)requested Request))].
   + intros observer Different;eapply mutex_frame;[reflexivity| |reflexivity].
     exact(SourceSchedulerMutexCallerFrames.requested(R.mutex s)actor requested Request observer Different).
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + split;[exists previous;exact ReturnedLocal|].
     eapply acquired_protected;[exact(proj1(proj1 Before))|exact Acquire|reflexivity].
   + intros observer Different;eapply mutex_frame;[reflexivity| |reflexivity].
     exact(SourceSchedulerMutexCallerFrames.acquired(R.mutex s)actor acquired Acquire observer Different).
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + exact(task_at s actor _ At(proj2 Before actor)).
   + intros observer Different;apply queue_frame;[reflexivity|].
     exact(SourceTypedRefThreadFrames.invoke_other bool unit(R.ref s)actor H.Get raw Invoke observer Different).
 - split.
   + exact(RC.preserved_step hash base gate ds jobs _ _ _ Actual(proj1 Before)).
   + intro observer;destruct(Nat.eq_dec observer actor)as[Same|Different].
     * subst observer;pose proof(task_at s actor task At(proj2 Before actor))as Own.
       unfold TaskFit;cbn[R.common_changed R.tasks];rewrite At.
       destruct task as[birth pc];cbn[R.taskPC]in Pending,Own|-*;destruct pc as[old|timing low high idle].
       -- destruct old;cbn[R.StopPending]in Pending;try contradiction;exact Own.
       -- destruct idle;cbn[R.StopPending]in Pending;try contradiction;exact Own.
     * eapply task_frame with (before:=s);[reflexivity| |exact(proj2 Before observer)].
       apply queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.tick_other bool unit(R.ref s)actor raw event Tick observer Different)].
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + exact(task_at s actor _ At(proj2 Before actor)).
   + intros observer Different;apply common_frame;reflexivity.
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + pose proof(task_at s actor _ At(proj2 Before actor))as Old.
     cbn [R.taskPC PCFit IdleFit];split;[apply IR.selected|split;[exact(proj2 Old)|split;[exact I|split;[exact I|exact(proj1 Entry)]]]].
   + intros observer Different;eapply entry_frame;[reflexivity|exact Different|reflexivity].
 - destruct(selected_read hash base gate ds jobs s actor birth timing low high pc Before At)
   as[ReadBefore[Coherent[Retained Stop]]].
   destruct(I.held_read_one Packet hash base gate ds jobs actor _ _ Read ReadBefore Coherent Retained)
   as[ReadAfter[CoherentAfter RetainedAfter]].
   eapply updated_preserved;[exact Actual|exact Before| |].
   + cbn [R.taskPC PCFit IdleFit].
     refine (selected_held_after hash base gate ds jobs _ _ _ _ _ ReadAfter
       eq_refl CoherentAfter RetainedAfter _); [reflexivity|exact Stop].
   + intros observer Different;eapply local_read_frame;[exact Read|exact NotPending|reflexivity|exact Different|reflexivity].
 - destruct(selected_read hash base gate ds jobs s actor birth timing low high L.PendingRead Before At)
   as[ReadBefore[Coherent[Retained Stop]]].
   pose proof(L.resume Packet actor(R.queue s)value Pending Reply)as Read.
   destruct(I.held_read_one Packet hash base gate ds jobs actor _ _ Read ReadBefore Coherent Retained)
   as[ReadAfter[CoherentAfter RetainedAfter]].
   eapply updated_preserved;[exact Actual|exact Before| |].
   + cbn [R.taskPC PCFit IdleFit].
     refine (selected_held_after hash base gate ds jobs _ _ _ _ _ ReadAfter
       eq_refl CoherentAfter RetainedAfter _); [reflexivity|exact Stop].
   + intros observer Different;eapply resume_frame;[reflexivity|exact Different|reflexivity].
 - eapply count_preserved;[exact Before|exact Tick|exact Observe].
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + split;[exists(Some 0);exact ReturnedLocal|exact(proj2(MF.sleeping actor(R.mutex s)sleeping Wait))].
   + intros observer Different;eapply mutex_frame;[reflexivity| |reflexivity].
     exact(IA.waiting_other(R.mutex s)actor sleeping Wait observer Different).
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + pose proof(task_at s actor _ At(proj2 Before actor))as Read.
     split;[exists(Some value);exact ReturnedLocal|exact(proj1(proj2 Read))].
   + intros observer Different;apply common_frame;reflexivity.
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + split;[exists previous;exact ReturnedLocal|right;exact(proj2(MF.unlocked actor(R.mutex s)released Unlock))].
   + intros observer Different;eapply mutex_frame;[reflexivity| |reflexivity].
     exact(SourceSchedulerMutexCallerFrames.unlocked(R.mutex s)actor released Unlock observer Different).
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + split;[exists previous;exact ReturnedLocal|].
     eapply acquired_protected;[exact(proj1(proj1 Before))|exact Acquire|reflexivity].
   + intros observer Different;eapply mutex_frame;[reflexivity| |reflexivity].
     exact(SourceSchedulerMutexCallerFrames.acquired(R.mutex s)actor acquired Acquire observer Different).
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + exact(task_at s actor _ At(proj2 Before actor)).
   + intros observer Different;apply queue_frame;[reflexivity|].
     exact(SourceTypedRefThreadFrames.invoke_other bool unit(R.ref s)actor H.Get raw Invoke observer Different).
 - eapply updated_preserved;[exact Actual|exact Before| |].
   + pose proof(task_at s actor _ At(proj2 Before actor))as Own;destruct answer;exact Own.
   + intros observer Different;apply common_frame;reflexivity.
Qed.
Theorem preserved hash base gate ds jobs before actors after:
 R.Runs before actors after->Invariant hash base gate ds jobs before->Invariant hash base gate ds jobs after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply preserved_step;[exact H|exact Before]]. Qed.

Theorem embedded_initialized
 (mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool)stride programs actors old:
 W.Runs ds hash base gate jobs sharedId noMark(W.initial ds hash base gate jobs stride programs)actors old->
 Invariant hash base gate ds jobs(R.embed old).
Proof.
 intro History.
 pose proof(W.initialized_scheduler mode fuel pins ds hash parts base gate jobs sharedId noMark stride programs actors old History)as Physical.
 pose proof(B.tracked_reachable ds hash base gate jobs sharedId noMark stride programs actors old History)as Locals.
 pose proof(B.protocol_reachable ds hash base gate jobs sharedId noMark stride programs actors old History)as Protocol.
 split.
 - destruct Physical as[Good[Quiet[Active[Only Finite]]]];split;[exact Good|split;[exact Quiet|split;assumption]].
 - intro actor;unfold TaskFit;change(match option_map R.embedded_task(W.workers old actor)with
   |None=>Returned(R.embed old)actor /\ Free(R.embed old)actor
   |Some task=>PCFit(R.embed old)actor(R.taskPC task)end).
   destruct(W.workers old actor)as[[birth pc]|]eqn:At.
   + cbn[option_map R.embedded_task R.taskPC W.workerPC];destruct pc;
     try solve[split;
      [apply Locals;unfold B.busy;rewrite At;reflexivity|
       destruct(Locals actor ltac:(unfold B.busy;rewrite At;reflexivity))as[reply Done];
       exact(CP.returned Packet actor(W.scheduler old)reply(Protocol actor)Done)]].
     exact(Protocol actor).
   + cbn[option_map];split.
     * apply Locals;unfold B.busy;rewrite At;reflexivity.
     * destruct(Locals actor ltac:(unfold B.busy;rewrite At;reflexivity))as[answer Done].
       exact(CP.returned Packet actor(W.scheduler old)answer(Protocol actor)Done).
Qed.
Theorem initialized_history
 (mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool)stride programs prior old later after:
 W.Runs ds hash base gate jobs sharedId noMark(W.initial ds hash base gate jobs stride programs)prior old->
 R.Runs(R.embed old)later after->Invariant hash base gate ds jobs after.
Proof.
 intros Prefix Later;eapply preserved;[exact Later|].
 exact(embedded_initialized mode fuel pins ds hash parts base gate jobs sharedId noMark stride programs prior old Prefix).
Qed.
Theorem done_read_facts hash base gate ds jobs s actor birth timing low high value:
 Invariant hash base gate ds jobs s->
 R.tasks s actor=Some(R.task birth(R.Idle timing low high(R.HeldCount(L.DoneRead value))))->
 value=V.value Packet(R.queue s) /\ T.threads(L.ref Packet(R.queue s))actor=T.Returned(inl value) /\
 FalseStop s actor /\ Protected s actor /\
 value=SourceTreeCore.size(SourceDeferredCriticalStages.tree(K.queue(N.control(X.raw Packet(R.queue s))))).
Proof.
 intros Before At;pose proof(task_at s actor _ At(proj2 Before actor))as Read.
 destruct(selected_read hash base gate ds jobs s actor birth timing low high(L.DoneRead value)Before At)
 as[ReadInvariant[Current[Reply Stop]]].
 change(value=V.value Packet(R.queue s))in Current.
 change(T.threads(L.ref Packet(R.queue s))actor=T.Returned(inl value))in Reply.
 split;[exact Current|split;[exact Reply|split;[exact Stop|split;[exact(proj1(proj2 Read))|]]]].
 rewrite Current;exact(V.idle_size Packet actor hash base gate ds jobs(L.mkState Packet(R.queue s)(L.DoneRead value))ReadInvariant).
Qed.
End SourceParallelRefinedQueueCountInvariant.
Print Assumptions SourceParallelRefinedQueueCountInvariant.selected_read.
Print Assumptions SourceParallelRefinedQueueCountInvariant.locked_ambient.
Print Assumptions SourceParallelRefinedQueueCountInvariant.preserved_step.
Print Assumptions SourceParallelRefinedQueueCountInvariant.initialized_history.
Print Assumptions SourceParallelRefinedQueueCountInvariant.done_read_facts.
