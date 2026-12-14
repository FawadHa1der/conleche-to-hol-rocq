(** Source-only preservation of the bounded, separate stopWorkers suffix.
    Generalized nonzero worker fits coexist with main's actual Swap true
    and Acquiring/Held phases. No source-entry or cleanup edge is added.
    Old G/S predicates are recovered only in their compatible phases.
    Actual dependency analysis, compilation and kernel audit are pending. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelWorkerStopSuffix SourceParallelRefinedMainQueueInvariant
 SourceParallelRefinedStopWorkerFrames SourceParallelRefinedNotificationTransport
 SourceParallelRefinedQueueCountInvariant SourceParallelRefinedQueueCore
 SourceParallelRefinedStopInvariant SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelHeldEntryRuntime
 SourceParallelCallerMachine SourceParallelWorkerWaitEntryPhases
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions
 SourceSchedulerIdleMutexFacts SourceSchedulerMutex SourceSchedulerMutexCallerFrames
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefGetCall SourceTypedRefThreadFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopSuffixInvariant.
(* Reuse G, S, R, W, C without exporting nested copies. *)
Import SourceParallelRefinedNotificationTransport.
Module SS:=SourceParallelWorkerStopSuffix.
Module HE:=SourceParallelHeldEntryRuntime.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module IA:=SourceSchedulerIdleMutexActions.
Module MF:=SourceSchedulerIdleMutexFacts.
Module MFC:=SourceSchedulerMutexCallerFrames.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module Get:=SourceTypedRefGetCall.
Definition Packet:=R.Packet.

Lemma stopped_queue mode hash base gate ds jobs before raw:
 SourceParallelRefinedMainQueueInvariant.Valid mode hash base gate ds jobs before->
 (forall observer,observer<>0->P.threads raw observer=P.threads(R.ref before)observer)->
 SourceParallelRefinedMainQueueInvariant.Valid mode hash base gate ds jobs(R.common_changed before(W.stopped(R.common before)raw)).
Proof.
 intros[Absent[Core[Workers[Returned Phase]]]]Frame.
 split;[exact Absent|split].
 - eapply SourceParallelRefinedQueueCore.queue_frame;[reflexivity|exact Core].
 - split.
   + intros observer Nonzero;eapply G.task_frame with (before:=before);[reflexivity| |exact(Workers observer Nonzero)].
     apply G.queue_frame;[reflexivity|exact(Frame observer Nonzero)].
   + split;[exact Returned|destruct mode;exact Phase].
Qed.

(** This is a proof helper, not an execution rule. Each closed main case
    below derives its actual guard, every other-thread frame, and new fit. *)
Lemma main_mutex beforemode aftermode hash base gate ds jobs before operation mutex:
 SourceParallelRefinedMainQueueInvariant.Valid beforemode hash base gate ds jobs before->
 IA.Allowed operation(X.raw Packet(R.queue before))->IA.run operation 0(R.mutex before)=Some mutex->
 (forall observer,observer<>0->M.threads mutex observer=M.threads(R.mutex before)observer)->
 SourceParallelRefinedMainQueueInvariant.PhaseFit aftermode(R.common_changed before(R.mutex_common before mutex))->
 SourceParallelRefinedMainQueueInvariant.Valid aftermode hash base gate ds jobs(R.common_changed before(R.mutex_common before mutex)).
Proof.
 intros[Absent[Core[Workers[[answer Returned]Phase]]]]Allowed Actual Other NewPhase.
 split;[exact Absent|split].
 - eapply SourceParallelRefinedQueueCore.idle with(operation:=operation)(actor:=0)(answer:=answer);
   [exact Core|exact Returned|exact Allowed|exact Actual|reflexivity].
 - split.
   + intros observer Nonzero;eapply G.task_frame with (before:=before);[reflexivity| |exact(Workers observer Nonzero)].
     eapply G.mutex_frame;[reflexivity|exact(Other observer Nonzero)|reflexivity].
   + split;[exists answer;exact Returned|exact NewPhase].
Qed.

Lemma stop_available s:SS.MainStop s->SS.pc s<>SS.SetPending->Get.Available bool unit 0(SS.ref s).
Proof. unfold SS.MainStop;destruct(SS.pc s);intros Before Different;try exact Before;contradiction. Qed.
Lemma stop_written s:SS.StopValue s->SS.pc s<>SS.SetBegin->SS.pc s<>SS.SetPending->P.Good true(SS.ref s).
Proof. intros[Good Written];exact Written. Qed.
Lemma lift_valid hash base gate ds jobs s out next:
 SourceParallelRefinedMainQueueInvariant.Valid(SS.mode next)hash base gate ds jobs out->SourceParallelRefinedStopWorkerFrames.Workers out->
 (match next with SS.SetPending=>P.threads(R.ref out)0=P.WaitingSwap true|_=>Get.Available bool unit 0(R.ref out)end)->
 (exists value,P.Good value(R.ref out))->
 (next<>SS.SetBegin->next<>SS.SetPending->P.Good true(R.ref out))->
 SS.Valid hash base gate ds jobs(SS.lift s out next).
Proof.
 intros Queue Workers Main Good Written;unfold SS.Valid;rewrite SS.view_lift.
 split;[exact Queue|split;[exact Workers|split]].
 - unfold SS.MainStop,SS.ref;rewrite SS.view_lift;exact Main.
 - unfold SS.StopValue,SS.ref;rewrite SS.view_lift;split;assumption.
Qed.

Theorem old_queue_projection hash base gate ds jobs s:
 SS.Valid hash base gate ds jobs s->SS.mode(SS.pc s)=SourceParallelRefinedMainQueueInvariant.FreeMain->G.Invariant hash base gate ds jobs(SS.view s).
Proof. intros[Queue Rest]Free;rewrite Free in Queue;apply SourceParallelRefinedMainQueueInvariant.free_projection;exact Queue. Qed.
Theorem old_stop_projection hash base gate ds jobs s:
 SS.Valid hash base gate ds jobs s->SS.pc s<>SS.SetPending->S.Invariant(SS.view s).
Proof.
 intros[Queue[Workers[Main Value]]]NotPending observer;destruct(Nat.eq_dec observer 0)as[Same|Different].
 - subst observer;unfold S.busy;rewrite(SourceParallelRefinedMainQueueInvariant.absent _ _ _ _ _ _ _ Queue).
   exact(stop_available s Main NotPending).
 - exact(Workers observer Different).
Qed.

Theorem worker_preserved hash base gate ds jobs s actor out:
 R.Step(SS.view s)actor out->actor<>0->SS.Valid hash base gate ds jobs s->
 SS.Valid hash base gate ds jobs(SS.lift s out(SS.pc s)).
Proof.
 intros Actual Nonzero[Queue[Workers[Main[[value Good]Written]]]].
 apply lift_valid.
 - eapply SourceParallelRefinedMainQueueInvariant.worker_one;[exact Actual|exact Nonzero|exact Queue].
 - eapply SourceParallelRefinedStopWorkerFrames.worker_classified;[exact Actual|exact Nonzero|exact Workers].
 - pose proof(SourceParallelRefinedStopWorkerFrames.worker_main_thread _ _ _ Actual Nonzero)as Frame.
   unfold SS.MainStop in Main;unfold SS.ref in Main.
   destruct(SS.pc s);unfold Get.Available in *;rewrite Frame;exact Main.
 - exists value;eapply SourceParallelRefinedStopWorkerFrames.worker_good;[exact Actual|exact Good].
 - intros NotBegin NotPending;eapply SourceParallelRefinedStopWorkerFrames.worker_good;[exact Actual|exact(Written NotBegin NotPending)].
Qed.

Theorem invoke_preserved hash base gate ds jobs s raw:
 SS.pc s=SS.SetBegin->H.invoke bool unit 0(H.Swap true)(SS.ref s)=Some raw->
 SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.stopped s raw SS.SetPending).
Proof.
 intros At Invoke[Queue[Workers[Main[[value Good]Written]]]].
 unfold SS.stopped;apply lift_valid.
 - apply stopped_queue;[rewrite At in Queue;exact Queue|].
   intros observer Nonzero;eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Nonzero].
 - eapply SourceParallelRefinedStopWorkerFrames.main_invoke;[exact Invoke|exact Workers].
 - change(P.threads raw 0=P.WaitingSwap true).
   rewrite(SourceTypedRefThreadFrames.invoke_owner bool unit(SS.ref s)0(H.Swap true)raw Invoke);reflexivity.
 - exists value;eapply H.invoke_valid;[exact Good|exact Invoke].
 - intros NotBegin NotPending;exfalso;apply NotPending;reflexivity.
Qed.
Theorem blocked_preserved hash base gate ds jobs s raw:
 SS.pc s=SS.SetPending->P.tick 0(SS.ref s)=Some(raw,P.Silent)->
 SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.stopped s raw SS.SetPending).
Proof.
 intros At Tick[Queue[Workers[Main[[value Good]Written]]]].
 unfold SS.MainStop in Main;rewrite At in Main.
 destruct(SourceParallelRefinedStopWorkerFrames.swap_blocked(SS.ref s)raw Main Tick)as[Empty Same].
 unfold SS.stopped;apply lift_valid.
 - apply stopped_queue;[rewrite At in Queue;exact Queue|intros;rewrite Same;reflexivity].
 - eapply SourceParallelRefinedStopWorkerFrames.main_tick;[exact Tick|exact Workers].
 - change(P.threads raw 0=P.WaitingSwap true);rewrite Same;exact Main.
 - exists value;change(P.Good value raw);rewrite Same;exact Good.
 - intros NotBegin NotPending;exfalso;apply NotPending;reflexivity.
Qed.
Theorem exchange_preserved hash base gate ds jobs s raw old:
 SS.pc s=SS.SetPending->P.tick 0(SS.ref s)=Some(raw,P.Swapped 0 old true)->
 SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.stopped s raw SS.LockBegin).
Proof.
 intros At Tick[Queue[Workers[Main[[value Good]Written]]]].
 unfold SS.MainStop in Main;rewrite At in Main.
 pose proof(SourceParallelRefinedStopWorkerFrames.swap_written(SS.ref s)raw old Main Tick)as[Cell Reply].
 pose proof(SourceParallelRefinedStopWorkerFrames.swap_good value(SS.ref s)raw old Good Tick)as After.
 unfold SS.stopped;apply lift_valid.
 - apply stopped_queue;[rewrite At in Queue;exact Queue|].
   intros observer Nonzero;eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Nonzero].
 - eapply SourceParallelRefinedStopWorkerFrames.main_tick;[exact Tick|exact Workers].
 - right;exists(inl old);exact Reply.
 - exists true;exact After.
 - intros;exact After.
Qed.

Theorem request_preserved hash base gate ds jobs s mutex:
 SS.pc s=SS.LockBegin->M.begin 0(SS.mutex s)=Some mutex->
 SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.mutexed s mutex SS.LockPending).
Proof.
 intros At Request[Queue[Workers[Main Value]]].
 pose proof(stop_available s Main ltac:(rewrite At;discriminate))as Available.
 pose proof(stop_written s Value ltac:(rewrite At;discriminate)ltac:(rewrite At;discriminate))as Good.
 unfold SS.mutexed;apply lift_valid.
 - eapply main_mutex with(beforemode:=SourceParallelRefinedMainQueueInvariant.FreeMain)(operation:=IA.Request).
   + rewrite At in Queue;exact Queue.
   + exact I.
   + exact Request.
   + intros observer Nonzero;exact(MFC.requested(SS.mutex s)0 mutex Request observer Nonzero).
   + exact(proj2(MF.requested 0(SS.mutex s)mutex Request)).
 - apply SourceParallelRefinedStopWorkerFrames.common_frame;[reflexivity|exact Workers].
 - exact Available.
 - exists true;exact Good.
 - intros;exact Good.
Qed.
Theorem acquire_preserved hash base gate ds jobs s mutex:
 SS.pc s=SS.LockPending->M.acquire 0(SS.mutex s)=Some mutex->
 SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.mutexed s mutex SS.Unlock).
Proof.
 intros At Acquire[Queue[Workers[Main Value]]].
 pose proof(stop_available s Main ltac:(rewrite At;discriminate))as Available.
 pose proof(stop_written s Value ltac:(rewrite At;discriminate)ltac:(rewrite At;discriminate))as Good.
 unfold SS.mutexed;apply lift_valid.
 - eapply main_mutex with(beforemode:=SourceParallelRefinedMainQueueInvariant.AcquiringMain)(operation:=IA.Acquire).
   + rewrite At in Queue;exact Queue.
   + exact I.
   + exact Acquire.
   + intros observer Nonzero;exact(MFC.acquired(SS.mutex s)0 mutex Acquire observer Nonzero).
   + eapply G.acquired_protected;[exact(proj1(SourceParallelRefinedMainQueueInvariant.core _ _ _ _ _ _ _ Queue))|exact Acquire|reflexivity].
 - apply SourceParallelRefinedStopWorkerFrames.common_frame;[reflexivity|exact Workers].
 - exact Available.
 - exists true;exact Good.
 - intros;exact Good.
Qed.
Theorem unlock_preserved hash base gate ds jobs s mutex:
 SS.pc s=SS.Unlock->M.unlock 0(SS.mutex s)=Some mutex->
 SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.mutexed s mutex SS.NotifyAll).
Proof.
 intros At UnlockCall[Queue[Workers[Main Value]]].
 pose proof(stop_available s Main ltac:(rewrite At;discriminate))as Available.
 pose proof(stop_written s Value ltac:(rewrite At;discriminate)ltac:(rewrite At;discriminate))as Good.
 pose proof(SourceParallelRefinedMainQueueInvariant.phase _ _ _ _ _ _ _ Queue)as Protected;rewrite At in Protected.
 change(G.Protected(SS.view s)0)in Protected.
 unfold SS.mutexed;apply lift_valid.
 - eapply main_mutex with(beforemode:=SourceParallelRefinedMainQueueInvariant.HeldMain)(operation:=IA.Release).
   + rewrite At in Queue;exact Queue.
   + exact(proj1(proj2 Protected)).
   + exact UnlockCall.
   + intros observer Nonzero;exact(MFC.unlocked(SS.mutex s)0 mutex UnlockCall observer Nonzero).
   + right;exact(proj2(MF.unlocked 0(SS.mutex s)mutex UnlockCall)).
 - apply SourceParallelRefinedStopWorkerFrames.common_frame;[reflexivity|exact Workers].
 - exact Available.
 - exists true;exact Good.
 - intros;exact Good.
Qed.
Theorem notify_preserved hash base gate ds jobs s:
 SS.pc s=SS.NotifyAll->SS.Valid hash base gate ds jobs s->SS.Valid hash base gate ds jobs(SS.notified s).
Proof.
 intros At Before;pose proof Before as[Queue[Workers[Main Value]]].
 pose proof(old_queue_projection hash base gate ds jobs s Before ltac:(rewrite At;reflexivity))as OldQueue.
 pose proof(old_stop_projection hash base gate ds jobs s Before ltac:(rewrite At;discriminate))as OldStop.
 pose proof(SourceParallelRefinedNotificationTransport.wake_all_invariant hash base gate ds jobs(SS.view s)OldQueue)as AfterQueue.
 pose proof(proj2(SourceParallelRefinedNotificationTransport.stop_fit_transport(SS.view s)OldStop))as AfterStop.
 pose proof(stop_available s Main ltac:(rewrite At;discriminate))as Available.
 pose proof(stop_written s Value ltac:(rewrite At;discriminate)ltac:(rewrite At;discriminate))as Good.
 unfold SS.notified;apply lift_valid.
 - apply SourceParallelRefinedMainQueueInvariant.embedded_free;[exact AfterQueue|].
   change(option_map SourceParallelRefinedNotificationTransport.wake_task(R.tasks(SS.view s)0)=None).
   rewrite(SourceParallelRefinedMainQueueInvariant.absent _ _ _ _ _ _ _ Queue);reflexivity.
 - intros observer Nonzero;exact(AfterStop observer).
 - exact Available.
 - exists true;exact Good.
 - intros;exact Good.
Qed.

Theorem notify_pointwise hash base gate ds jobs s:
 SS.pc s=SS.NotifyAll->SS.Valid hash base gate ds jobs s->
 SS.Step s 0(SS.notified s) /\
 (forall actor birth timing low high,
  SS.tasks s actor=Some(R.task birth(R.Idle timing low high R.Sleeping))->
  SS.tasks(SS.notified s)actor=Some(R.task birth(R.Idle timing low high R.Reacquiring))) /\
 (forall actor,M.threads(SS.mutex s)actor<>M.Sleeping->SS.tasks(SS.notified s)actor=SS.tasks s actor) /\
 (forall actor,M.threads(SS.mutex(SS.notified s))actor<>M.Sleeping) /\
 M.owner(SS.mutex(SS.notified s))=M.owner(SS.mutex s).
Proof.
 intros At Before;pose proof(old_queue_projection hash base gate ds jobs s Before ltac:(rewrite At;reflexivity))as Old.
 destruct(SourceParallelRefinedNotificationTransport.wake_all_tasks hash base gate ds jobs(SS.view s)Old)as[Selected[Awake[Physical[Tasks Owner]]]].
 split;[apply SS.notify_all;exact At|split;[exact Selected|split;[exact Awake|split;assumption]]].
Qed.

Theorem preserved_step hash base gate ds jobs before actor after:
 SS.Step before actor after->SS.Valid hash base gate ds jobs before->SS.Valid hash base gate ds jobs after.
Proof.
 intro Run;destruct Run;intro Before.
 - eapply invoke_preserved;eassumption.
 - eapply blocked_preserved;eassumption.
 - eapply exchange_preserved;eassumption.
 - eapply request_preserved;eassumption.
 - eapply acquire_preserved;eassumption.
 - eapply unlock_preserved;eassumption.
 - eapply notify_preserved;eassumption.
 - eapply worker_preserved;eassumption.
Qed.
Theorem preserved hash base gate ds jobs before actors after:
 SS.Runs before actors after->SS.Valid hash base gate ds jobs before->SS.Valid hash base gate ds jobs after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply preserved_step;eassumption]. Qed.

(** A fit embedding is not an execution edge from spawn/commit into stop. *)
Theorem entry_fit hash base gate ds jobs old cleanup caller:
 G.Invariant hash base gate ds jobs old->S.Invariant old->R.tasks old 0=None->
 (exists value,P.Good value(R.ref old))->SS.Valid hash base gate ds jobs(SS.at_set_begin old cleanup caller).
Proof.
 intros Queue Stop Absent Good;unfold SS.Valid;rewrite SS.initial_view;split.
 - apply SourceParallelRefinedMainQueueInvariant.embedded_free;assumption.
 - split;[intros observer Nonzero;exact(Stop observer)|split].
   + change(Get.Available bool unit 0(R.ref old));pose proof(Stop 0)as Main.
     unfold S.busy in Main;rewrite Absent in Main;exact Main.
   + split;[exact Good|intros NotBegin NotPending;exfalso;apply NotBegin;reflexivity].
Qed.

Lemma worker_selected before actor after:R.Step before actor after->exists task,R.tasks before actor=Some task.
Proof. intro Run;destruct Run;eexists;eassumption. Qed.
Lemma worker_keeps_zero before actor after:R.Step before actor after->R.tasks before 0=None->R.tasks after 0=None.
Proof.
 intros Run Absent;destruct(worker_selected _ _ _ Run)as[task At].
 assert(Different:0<>actor)by(intro Same;subst actor;rewrite Absent in At;discriminate).
 rewrite(R.step_other _ _ _ Run 0 Different);exact Absent.
Qed.
Lemma history_keeps_zero before actors after:R.Runs before actors after->R.tasks before 0=None->R.tasks after 0=None.
Proof. intro Run;induction Run;intro Absent;[exact Absent|apply IHRun;eapply worker_keeps_zero;eassumption]. Qed.

(** This derives the local fit from actual old prefix histories. It does
    not claim that those prefixes have reached the real stop call site. *)
Theorem initialized_entry_fit
 (mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool)stride programs prior old later after cleanup caller:
 W.Runs ds hash base gate jobs sharedId noMark(W.initial ds hash base gate jobs stride programs)prior old->
 R.Runs(R.embed old)later after->SS.Valid hash base gate ds jobs(SS.at_set_begin after cleanup caller).
Proof.
 intros Prefix Later.
 pose proof(G.initialized_history mode fuel pins ds hash parts base gate jobs sharedId noMark stride programs prior old later after Prefix Later)as Queue.
 destruct(S.initialized_history ds hash base gate jobs sharedId noMark stride programs prior old later after Prefix Later)as[Stop Good].
 apply entry_fit;[exact Queue|exact Stop| |exact Good].
 eapply history_keeps_zero;[exact Later|].
 change(option_map R.embedded_task(W.workers old 0)=None).
 rewrite(W.reachable_main_separation ds hash base gate jobs sharedId noMark stride programs prior old Prefix);reflexivity.
Qed.

Section Projection.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma idle_caller s operation mutex:SS.Valid hash base gate ds jobs s->
 IA.Allowed operation(X.raw Packet(SS.queue s))->IA.run operation 0(SS.mutex s)=Some mutex->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(SS.common s)(R.mutex_common(SS.view s)mutex).
Proof.
 intros[Queue Rest]Allowed Actual;destruct(SourceParallelRefinedMainQueueInvariant.returned _ _ _ _ _ _ _ Queue)as[answer At].
 exact(R.idle_caller mode fuel pins ds hash parts base gate jobs(SS.view s)0 operation answer mutex At Allowed Actual).
Qed.
Theorem extended_or_local before actor after:SS.Step before actor after->SS.Valid hash base gate ds jobs before->
 SS.common after=SS.common before \/
 HE.Step mode fuel pins ds hash parts base gate jobs(SS.common before)(SS.common after).
Proof.
 intro Run;destruct Run as
 [s raw At Invoke|s raw At Tick|s raw old At Tick|s raw At Request|s raw At Acquire|
 s raw At UnlockCall|s At|s actor out Nonzero Actual];intro Before.
 - right;apply HE.primitive;eapply C.stopping;eapply H.call;exact Invoke.
 - right;apply HE.primitive;eapply C.stopping;eapply H.advance;exact Tick.
 - right;apply HE.primitive;eapply C.stopping;eapply H.advance;exact Tick.
 - right;apply HE.primitive;eapply idle_caller with(operation:=IA.Request);[exact Before|exact I|exact Request].
 - right;apply HE.primitive;eapply idle_caller with(operation:=IA.Acquire);[exact Before|exact I|exact Acquire].
 - right;apply HE.primitive;eapply idle_caller with(operation:=IA.Release);[exact Before| |exact UnlockCall].
   pose proof(SourceParallelRefinedMainQueueInvariant.phase _ _ _ _ _ _ _(proj1 Before))as Protected;rewrite At in Protected.
   exact(proj1(proj2 Protected)).
 - right;apply HE.primitive;eapply idle_caller with(operation:=IA.NotifyAll);[exact Before|exact I|reflexivity].
 - exact(R.extended_or_local mode fuel pins ds hash parts base gate jobs _ _ _ Actual).
Qed.
Theorem extended_history before actors after:SS.Runs before actors after->SS.Valid hash base gate ds jobs before->
 exists visits,HE.Trace mode fuel pins ds hash parts base gate jobs(SS.common before)visits(SS.common after).
Proof.
 intro Run;induction Run as[s|s actor mid actors out First Rest IH];intro Before.
 - exists[SS.common s];constructor.
 - destruct(IH(preserved_step hash base gate ds jobs _ _ _ First Before))as[visits Tail].
   destruct(extended_or_local _ _ _ First Before)as[Same|Actual].
   + exists visits;rewrite<-Same;exact Tail.
   + exists(SS.common s::visits);eapply HE.more;[exact Actual|exact Tail].
Qed.
End Projection.
End SourceParallelWorkerStopSuffixInvariant.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.old_queue_projection.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.old_stop_projection.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.preserved_step.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.notify_pointwise.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.entry_fit.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.initialized_entry_fit.
Print Assumptions SourceParallelWorkerStopSuffixInvariant.extended_history.
