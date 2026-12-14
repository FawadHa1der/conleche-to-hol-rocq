(** Source-only generalized queue slice for a separate main actor.
    Worker actor zero stays absent from the authoritative task table.
    Its returned queue local can be Free, Acquiring, or protected Held;
    every nonzero actor retains the exact old task-indexed predicate.
    The sixteen existing worker rules are unchanged. No old whole queue
    invariant is assumed while main is Acquiring/Held, and no source
    stop entry, cleanup, notification rule or completed endpoint is added.
    Ordinary elaboration and kernel acceptance remain pending. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceParallelWorkerRefinedFoundation
 SourceParallelRefinedQueueCountInvariant SourceParallelRefinedQueueCore
 SourceParallelWorkerClaimMachine SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCallerProtocol
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorHeldReadValue
 SourceSchedulerQueueActorHeldReadInterference SourceSchedulerQueueActorIdleRead
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions
 SourceSchedulerIdleMutexFacts SourceSchedulerMutex SourceSchedulerMutexCallerFrames
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceSchedulerRawDeferredState
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceParallelRefinedMainQueueInvariant.
Module R:=SourceParallelWorkerRefinedFoundation.
Module G:=SourceParallelRefinedQueueCountInvariant.
Module RC:=SourceParallelRefinedQueueCore.
Module W:=SourceParallelWorkerClaimMachine.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module CP:=SourceSchedulerQueueActorCallerProtocol.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module V:=SourceSchedulerQueueActorHeldReadValue.
Module I:=SourceSchedulerQueueActorHeldReadInterference.
Module IR:=SourceSchedulerQueueActorIdleRead.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module IA:=SourceSchedulerIdleMutexActions.
Module MF:=SourceSchedulerIdleMutexFacts.
Module MFC:=SourceSchedulerMutexCallerFrames.
Module M:=SourceSchedulerMutex.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module Raw:=SourceSchedulerRawDeferredState.
Module T:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Definition Packet:=R.Packet.
Inductive MainMode:=FreeMain|AcquiringMain|HeldMain.
Definition PhaseFit mode(s:R.State):=match mode with
 |FreeMain=>G.Free s 0
 |AcquiringMain=>M.threads(R.mutex s)0=M.Acquiring
 |HeldMain=>G.Protected s 0 end.
Definition Valid mode hash base gate ds jobs(s:R.State):=
 R.tasks s 0=None /\ G.Core hash base gate ds jobs s /\
 (forall actor,actor<>0->G.TaskFit s actor) /\ G.Returned s 0 /\ PhaseFit mode s.

Lemma absent mode hash base gate ds jobs s:Valid mode hash base gate ds jobs s->R.tasks s 0=None.
Proof. intros[Absent Rest];exact Absent. Qed.
Lemma core mode hash base gate ds jobs s:Valid mode hash base gate ds jobs s->G.Core hash base gate ds jobs s.
Proof. intros[Absent[Core Rest]];exact Core. Qed.
Lemma workers mode hash base gate ds jobs s:Valid mode hash base gate ds jobs s->
 forall actor,actor<>0->G.TaskFit s actor.
Proof. intros[Absent[Core[Workers Rest]]];exact Workers. Qed.
Lemma returned mode hash base gate ds jobs s:Valid mode hash base gate ds jobs s->G.Returned s 0.
Proof. intros[Absent[Core[Workers[Returned Phase]]]];exact Returned. Qed.
Lemma phase mode hash base gate ds jobs s:Valid mode hash base gate ds jobs s->PhaseFit mode s.
Proof. intros[Absent[Core[Workers[Returned Phase]]]];exact Phase. Qed.

Theorem mutex_valid mode hash base gate ds jobs s:
 Valid mode hash base gate ds jobs s->M.Valid(R.mutex s).
Proof. intro Before;exact(RC.core_mutex_valid hash base gate ds jobs s(core mode hash base gate ds jobs s Before)). Qed.
Theorem held_owner mode hash base gate ds jobs s actor:
 Valid mode hash base gate ds jobs s->G.Protected s actor->M.owner(R.mutex s)=Some actor.
Proof. intros Before[Held Rest];exact(proj2(mutex_valid mode hash base gate ds jobs s Before actor)Held). Qed.
Theorem held_unique mode hash base gate ds jobs s first second:
 Valid mode hash base gate ds jobs s->G.Protected s first->G.Protected s second->first=second.
Proof.
 intros Before First Second;pose proof(held_owner mode hash base gate ds jobs s first Before First).
 pose proof(held_owner mode hash base gate ds jobs s second Before Second);congruence.
Qed.

(** Main's actual Returned local excludes it from active queue control even
    when its mutex phase is Acquiring or Held. No ordinary CP fit at zero
    is inferred, and no fake worker task is introduced there. *)
Lemma local_cases mode hash base gate ds jobs s observer:
 Valid mode hash base gate ds jobs s->G.Returned s observer \/
 CP.Valid Packet observer(R.queue s) \/ exists pc,G.HeldRead s observer pc.
Proof.
 intro Before;destruct(Nat.eq_dec observer 0)as[Same|Different].
 - subst observer;left;exact(returned mode hash base gate ds jobs s Before).
 - apply G.local_cases;exact(workers mode hash base gate ds jobs s Before observer Different).
Qed.
Lemma held_invariant mode hash base gate ds jobs s actor pc:
 Valid mode hash base gate ds jobs s->G.HeldRead s actor pc->
 L.Invariant Packet actor hash base gate ds jobs(L.mkState Packet(R.queue s)pc).
Proof.
 intros Before[At[Protect[Coherent[Reply Stop]]]].
 destruct(core mode hash base gate ds jobs s Before)as[Good[Quiet[Only Finite]]].
 destruct Protect as[Held[Inactive NoTxn]].
 split;[exact Good|split;[exact Quiet|split;[exact Held|split;[exact NoTxn|split;[exact At|]]]]].
 intros observer Different Active.
 destruct(local_cases mode hash base gate ds jobs s observer Before)
 as[[answer ReturnedLocal]|[Ordinary|[other Read]]].
 - cbn[L.runtime]in Active.
   change(Q.actors Packet(R.queue s)observer=Q.Ready(G.DP.Return answer))in ReturnedLocal.
   rewrite ReturnedLocal in Active;contradiction.
 - exact Ordinary.
 - assert(Equal:observer=actor).
   { eapply held_unique;[exact Before|exact(proj1(proj2 Read))|split;[exact Held|split;assumption]]. }
   contradiction.
Qed.
Theorem selected_read mode hash base gate ds jobs s actor birth timing low high pc:
 Valid mode hash base gate ds jobs s->actor<>0->
 R.tasks s actor=Some(R.task birth(R.Idle timing low high(R.HeldCount pc)))->
 L.Invariant Packet actor hash base gate ds jobs(L.mkState Packet(R.queue s)pc) /\
 V.Coherent Packet actor(L.mkState Packet(R.queue s)pc) /\
 I.Retained Packet actor(L.mkState Packet(R.queue s)pc) /\ G.FalseStop s actor.
Proof.
 intros Before Nonzero At.
 pose proof(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero))as Fit.
 change(G.HeldRead s actor pc)in Fit.
 split;[eapply held_invariant;[exact Before|exact Fit]|exact(proj2(proj2 Fit))].
Qed.

Lemma actor_basic before after observer:G.ActorFrame before after observer->G.BasicFrame before after observer.
Proof. intro Frame;exact(proj1 Frame). Qed.
Lemma phase_frame mode before after:G.BasicFrame before after 0->PhaseFit mode before->PhaseFit mode after.
Proof.
 intros Frame Before;destruct mode;cbn[PhaseFit]in Before|-*.
 - eapply G.free_frame;[exact Frame|exact Before].
 - rewrite(proj1(proj2 Frame));exact Before.
 - eapply G.protected_frame;[exact Frame|exact Before].
Qed.

(** No queue-value/reply equality is needed for main's phase. In particular
    count_tick uses only its phase-independent BasicFrame, not a held-read
    theorem applied outside its real L.Step domain. *)
Theorem main_frame before actor after:R.Step before actor after->actor<>0->G.BasicFrame before after 0.
Proof.
 intro Run;destruct Run as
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
 |s actor birth timing low high value At NonzeroValue ReturnedLocal FalseReply Count
 |s actor birth timing low high previous released At ReturnedLocal InactiveNow Unlock
 |s actor birth timing low high previous acquired At ReturnedLocal Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];intro Nonzero;assert(Different:0<>actor)by congruence.
 - apply actor_basic;apply G.common_frame;reflexivity.
 - apply actor_basic;eapply G.mutex_frame;[reflexivity|exact(MFC.requested(R.mutex s)actor requested Request 0 Different)|reflexivity].
 - apply actor_basic;eapply G.mutex_frame;[reflexivity|exact(MFC.acquired(R.mutex s)actor acquired Acquire 0 Different)|reflexivity].
 - apply actor_basic;apply G.queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.invoke_other bool unit(R.ref s)actor H.Get raw Invoke 0 Different)].
 - apply actor_basic;apply G.queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.tick_other bool unit(R.ref s)actor raw event Tick 0 Different)].
 - apply actor_basic;apply G.common_frame;reflexivity.
 - apply actor_basic;eapply G.entry_frame;[reflexivity|exact Different|reflexivity].
 - apply actor_basic;eapply G.local_read_frame;[exact Read|exact NotPending|reflexivity|exact Different|reflexivity].
 - apply actor_basic;eapply G.resume_frame;[reflexivity|exact Different|reflexivity].
 - exact (G.count_basic_frame s 0 raw event next Observe).
 - apply actor_basic;eapply G.mutex_frame;[reflexivity|exact(IA.waiting_other(R.mutex s)actor sleeping Wait 0 Different)|reflexivity].
 - apply actor_basic;apply G.common_frame;reflexivity.
 - apply actor_basic;eapply G.mutex_frame;[reflexivity|exact(MFC.unlocked(R.mutex s)actor released Unlock 0 Different)|reflexivity].
 - apply actor_basic;eapply G.mutex_frame;[reflexivity|exact(MFC.acquired(R.mutex s)actor acquired Acquire 0 Different)|reflexivity].
 - apply actor_basic;apply G.queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.invoke_other bool unit(R.ref s)actor H.Get raw Invoke 0 Different)].
 - apply actor_basic;apply G.common_frame;reflexivity.
Qed.

Lemma count_held_after mode hash base gate ds jobs s reader pc ticker raw event next:
 Valid mode hash base gate ds jobs s->G.HeldRead s reader pc->
 T.tick ticker(L.ref Packet(R.queue s))=Some(raw,event)->
 N.observe_count(X.raw Packet(R.queue s))raw event=Some next->
 G.HeldRead(R.common_changed s(R.queue_common s(X.refresh Packet(R.queue s)next)))reader pc.
Proof.
 intros Before Held Tick Observe.
 destruct(I.held_refresh Packet hash base gate ds jobs reader(R.queue s)pc ticker raw event next
  (held_invariant mode hash base gate ds jobs s reader pc Before Held)
  (proj1(proj2(proj2 Held)))(proj1(proj2(proj2(proj2 Held))))Tick Observe)
 as[After[Coherent[Reply[Value Control]]]].
 refine (G.selected_held_after hash base gate ds jobs _ _ _ _ _ After
   eq_refl Coherent Reply _).
 - reflexivity.
 - exact(proj2(proj2(proj2(proj2 Held)))).
Qed.
Lemma count_workers mode hash base gate ds jobs s ticker raw event next:
 Valid mode hash base gate ds jobs s->T.tick ticker(L.ref Packet(R.queue s))=Some(raw,event)->
 N.observe_count(X.raw Packet(R.queue s))raw event=Some next->
 forall observer,observer<>0->
 G.TaskFit(R.common_changed s(R.queue_common s(X.refresh Packet(R.queue s)next)))observer.
Proof.
 intros Before Tick Observe observer Nonzero.
 eapply G.task_transport with (before:=s);[reflexivity|exact(G.count_basic_frame s observer raw event next Observe)| |exact(workers mode hash base gate ds jobs s Before observer Nonzero)].
 intros pc Read;eapply count_held_after;[exact Before|exact Read|exact Tick|exact Observe].
Qed.
Lemma updated_workers mode hash base gate ds jobs s actor task runtime:
 Valid mode hash base gate ds jobs s->
 G.PCFit(R.updated s actor task runtime)actor(R.taskPC task)->
 (forall observer,observer<>actor->G.ActorFrame s(R.updated s actor task runtime)observer)->
 forall observer,observer<>0->G.TaskFit(R.updated s actor task runtime)observer.
Proof.
 intros Before Own Frame observer Nonzero;destruct(Nat.eq_dec observer actor)as[Same|Different].
 - subst observer;apply G.updated_fit;exact Own.
 - eapply G.task_frame;[apply R.updated_other;exact Different|exact(Frame observer Different)|exact(workers mode hash base gate ds jobs s Before observer Nonzero)].
Qed.

Theorem worker_fits mode hash base gate ds jobs before actor after:
 R.Step before actor after->actor<>0->Valid mode hash base gate ds jobs before->
 forall observer,observer<>0->G.TaskFit after observer.
Proof.
 intro Run;destruct Run as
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
 |s actor birth timing low high value At NonzeroValue ReturnedLocal FalseReply Count
 |s actor birth timing low high previous released At ReturnedLocal InactiveNow Unlock
 |s actor birth timing low high previous acquired At ReturnedLocal Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];intros Nonzero Before.
 - eapply updated_workers;[exact Before| |].
   + exact(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero)).
   + intros observer Different;apply G.common_frame;reflexivity.
 - eapply updated_workers;[exact Before| |].
   + split;[exists previous;exact ReturnedLocal|exact(proj2(MF.requested actor(R.mutex s)requested Request))].
   + intros observer Different;eapply G.mutex_frame;[reflexivity|exact(MFC.requested(R.mutex s)actor requested Request observer Different)|reflexivity].
 - eapply updated_workers;[exact Before| |].
   + split;[exists previous;exact ReturnedLocal|].
     eapply G.acquired_protected;[exact(proj1(core mode hash base gate ds jobs s Before))|exact Acquire|reflexivity].
   + intros observer Different;eapply G.mutex_frame;[reflexivity|exact(MFC.acquired(R.mutex s)actor acquired Acquire observer Different)|reflexivity].
 - eapply updated_workers;[exact Before| |].
   + exact(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero)).
   + intros observer Different;apply G.queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.invoke_other bool unit(R.ref s)actor H.Get raw Invoke observer Different)].
 - intros observer OtherMain;destruct(Nat.eq_dec observer actor)as[Same|Different].
   + subst observer;pose proof(G.task_at s actor task At(workers mode hash base gate ds jobs s Before actor Nonzero))as Own.
     unfold G.TaskFit;cbn[R.common_changed R.tasks];rewrite At.
     destruct task as[birth pc];cbn[R.taskPC]in Pending,Own|-*;destruct pc as[old|timing low high idle].
     * destruct old;cbn[R.StopPending]in Pending;try contradiction;exact Own.
     * destruct idle;cbn[R.StopPending]in Pending;try contradiction;exact Own.
   + eapply G.task_frame with (before:=s);[reflexivity| |exact(workers mode hash base gate ds jobs s Before observer OtherMain)].
     apply G.queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.tick_other bool unit(R.ref s)actor raw event Tick observer Different)].
 - eapply updated_workers;[exact Before| |].
   + exact(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero)).
   + intros observer Different;apply G.common_frame;reflexivity.
 - eapply updated_workers;[exact Before| |].
   + pose proof(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero))as Old.
     cbn [R.taskPC G.PCFit G.IdleFit];split;[apply IR.selected|split;[exact(proj2 Old)|split;[exact I|split;[exact I|exact(proj1 Entry)]]]].
   + intros observer Different;eapply G.entry_frame;[reflexivity|exact Different|reflexivity].
 - destruct(selected_read mode hash base gate ds jobs s actor birth timing low high pc Before Nonzero At)
   as[ReadBefore[Coherent[Retained Stop]]].
   destruct(I.held_read_one Packet hash base gate ds jobs actor _ _ Read ReadBefore Coherent Retained)
   as[ReadAfter[CoherentAfter RetainedAfter]].
   eapply updated_workers;[exact Before| |].
   + cbn [R.taskPC G.PCFit G.IdleFit].
     refine (G.selected_held_after hash base gate ds jobs _ _ _ _ _ ReadAfter
       eq_refl CoherentAfter RetainedAfter _); [reflexivity|exact Stop].
   + intros observer Different;eapply G.local_read_frame;[exact Read|exact NotPending|reflexivity|exact Different|reflexivity].
 - destruct(selected_read mode hash base gate ds jobs s actor birth timing low high L.PendingRead Before Nonzero At)
   as[ReadBefore[Coherent[Retained Stop]]].
   pose proof(L.resume Packet actor(R.queue s)value Pending Reply)as Read.
   destruct(I.held_read_one Packet hash base gate ds jobs actor _ _ Read ReadBefore Coherent Retained)
   as[ReadAfter[CoherentAfter RetainedAfter]].
   eapply updated_workers;[exact Before| |].
   + cbn [R.taskPC G.PCFit G.IdleFit].
     refine (G.selected_held_after hash base gate ds jobs _ _ _ _ _ ReadAfter
       eq_refl CoherentAfter RetainedAfter _); [reflexivity|exact Stop].
   + intros observer Different;eapply G.resume_frame;[reflexivity|exact Different|reflexivity].
 - eapply count_workers;[exact Before|exact Tick|exact Observe].
 - eapply updated_workers;[exact Before| |].
   + split;[exists(Some 0);exact ReturnedLocal|exact(proj2(MF.sleeping actor(R.mutex s)sleeping Wait))].
   + intros observer Different;eapply G.mutex_frame;[reflexivity|exact(IA.waiting_other(R.mutex s)actor sleeping Wait observer Different)|reflexivity].
 - eapply updated_workers;[exact Before| |].
   + pose proof(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero))as Read.
     split;[exists(Some value);exact ReturnedLocal|exact(proj1(proj2 Read))].
   + intros observer Different;apply G.common_frame;reflexivity.
 - eapply updated_workers;[exact Before| |].
   + split;[exists previous;exact ReturnedLocal|right;exact(proj2(MF.unlocked actor(R.mutex s)released Unlock))].
   + intros observer Different;eapply G.mutex_frame;[reflexivity|exact(MFC.unlocked(R.mutex s)actor released Unlock observer Different)|reflexivity].
 - eapply updated_workers;[exact Before| |].
   + split;[exists previous;exact ReturnedLocal|].
     eapply G.acquired_protected;[exact(proj1(core mode hash base gate ds jobs s Before))|exact Acquire|reflexivity].
   + intros observer Different;eapply G.mutex_frame;[reflexivity|exact(MFC.acquired(R.mutex s)actor acquired Acquire observer Different)|reflexivity].
 - eapply updated_workers;[exact Before| |].
   + exact(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero)).
   + intros observer Different;apply G.queue_frame;[reflexivity|exact(SourceTypedRefThreadFrames.invoke_other bool unit(R.ref s)actor H.Get raw Invoke observer Different)].
 - eapply updated_workers;[exact Before| |].
   + pose proof(G.task_at s actor _ At(workers mode hash base gate ds jobs s Before actor Nonzero))as Own;destruct answer;exact Own.
   + intros observer Different;apply G.common_frame;reflexivity.
Qed.

Theorem worker_one mode hash base gate ds jobs before actor after:
 R.Step before actor after->actor<>0->Valid mode hash base gate ds jobs before->
 Valid mode hash base gate ds jobs after.
Proof.
 intros Run Nonzero Before;pose proof(main_frame before actor after Run Nonzero)as MainFrame.
 split.
 - rewrite(R.step_other before actor after Run 0 ltac:(congruence));exact(absent mode hash base gate ds jobs before Before).
 - split.
   + exact(RC.preserved_step hash base gate ds jobs before actor after Run(core mode hash base gate ds jobs before Before)).
   + split;[exact(worker_fits mode hash base gate ds jobs before actor after Run Nonzero Before)|split].
     * eapply G.returned_frame;[exact MainFrame|exact(returned mode hash base gate ds jobs before Before)].
     * eapply phase_frame;[exact MainFrame|exact(phase mode hash base gate ds jobs before Before)].
Qed.

Theorem free_projection hash base gate ds jobs s:
 Valid FreeMain hash base gate ds jobs s->G.Invariant hash base gate ds jobs s.
Proof.
 intro Before;split;[exact(core FreeMain hash base gate ds jobs s Before)|intro actor].
 destruct(Nat.eq_dec actor 0)as[Same|Different].
 - subst actor;unfold G.TaskFit;rewrite(absent FreeMain hash base gate ds jobs s Before).
   split;[exact(returned FreeMain hash base gate ds jobs s Before)|exact(phase FreeMain hash base gate ds jobs s Before)].
 - exact(workers FreeMain hash base gate ds jobs s Before actor Different).
Qed.
Theorem embedded_free hash base gate ds jobs s:
 G.Invariant hash base gate ds jobs s->R.tasks s 0=None->Valid FreeMain hash base gate ds jobs s.
Proof.
 intros[Core All]Absent;pose proof(All 0)as Main;unfold G.TaskFit in Main;rewrite Absent in Main.
 split;[exact Absent|split;[exact Core|split]].
 - intros actor Nonzero;exact(All actor).
 - exact Main.
Qed.
End SourceParallelRefinedMainQueueInvariant.
Print Assumptions SourceParallelRefinedMainQueueInvariant.selected_read.
Print Assumptions SourceParallelRefinedMainQueueInvariant.main_frame.
Print Assumptions SourceParallelRefinedMainQueueInvariant.worker_one.
Print Assumptions SourceParallelRefinedMainQueueInvariant.free_projection.
