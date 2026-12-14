(** Source-only bounded local stopWorkers suffix. Main actor zero remains
    absent from the worker task table. A real Swap true, lock request,
    acquisition, unlock and scheduler notifyAll are separate instructions.
    The worker alternative is exactly one frozen sixteen-rule worker step.
    Entry from commit/catch/report and the following promise cleanup are
    NOT implemented. No completed-call or arbitrary foreign constructor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine SourceParallelInstallTaskOrigins
 SourceParallelInstallSpawnPrefix SourceParallelTaskRegistration
 SourceParallelRefinedMainQueueInvariant SourceParallelRefinedStopInvariant
 SourceParallelRefinedStopWorkerFrames SourceParallelRefinedNotificationTransport
 SourceSchedulerMutex SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopSuffix.
(* Reuse the existing aliases R, W, C and S without exporting nested copies. *)
Import SourceParallelRefinedNotificationTransport.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module Get:=SourceTypedRefGetCall.
Inductive Site:=NormalStop|ExceptionalStop.
Inductive Phase:=SetBegin|SetPending|LockBegin|LockPending|Unlock|NotifyAll|Next.
Record State:=state{
 common:C.State W.Value;tasks:nat->option R.Task;
 origins:SourceParallelInstallTaskOrigins.Ledger;
 drainRef:P.State SourceParallelTaskRegistration.Drain unit;
 prefixMain:SourceParallelInstallSpawnPrefix.Phase;
 pc:Phase;resolveAll:bool;site:Site}.
Definition view s:=R.state(common s)(tasks s)(origins s)(drainRef s)(prefixMain s).
Definition lift s(out:R.State)next:=state(R.common out)(R.tasks out)(R.origins out)
 (R.drainRef out)(R.mainPC out)next(resolveAll s)(site s).
Definition at_set_begin(old:R.State)cleanup caller:=state(R.common old)(R.tasks old)(R.origins old)
 (R.drainRef old)(R.mainPC old)SetBegin cleanup caller.
Definition ref s:=R.ref(view s).
Definition queue s:=R.queue(view s).
Definition mutex s:=R.mutex(view s).
Definition stopped s raw next:=lift s(R.common_changed(view s)(W.stopped(common s)raw))next.
Definition mutexed s raw next:=lift s(R.common_changed(view s)(R.mutex_common(view s)raw))next.
Definition notified s:=lift s(SourceParallelRefinedNotificationTransport.wake_all_state(view s))Next.
Definition mode phase:=match phase with LockPending=>SourceParallelRefinedMainQueueInvariant.AcquiringMain|Unlock=>SourceParallelRefinedMainQueueInvariant.HeldMain|_=>SourceParallelRefinedMainQueueInvariant.FreeMain end.
Definition MainStop s:=match pc s with
 |SetPending=>P.threads(ref s)0=P.WaitingSwap true
 |_=>Get.Available bool unit 0(ref s)end.
Definition StopValue s:=(exists value,P.Good value(ref s)) /\
 (pc s<>SetBegin->pc s<>SetPending->P.Good true(ref s)).
Definition Valid hash base gate ds jobs s:=
 SourceParallelRefinedMainQueueInvariant.Valid(mode(pc s))hash base gate ds jobs(view s) /\ SourceParallelRefinedStopWorkerFrames.Workers(view s) /\ MainStop s /\ StopValue s.

Lemma view_lift s out next:view(lift s out next)=out.
Proof. destruct out;reflexivity. Qed.
Lemma initial_view old cleanup caller:view(at_set_begin old cleanup caller)=old.
Proof. destruct old;reflexivity. Qed.
Lemma stopped_view s raw next:view(stopped s raw next)=R.common_changed(view s)(W.stopped(common s)raw).
Proof. apply view_lift. Qed.
Lemma mutexed_view s raw next:view(mutexed s raw next)=R.common_changed(view s)(R.mutex_common(view s)raw).
Proof. apply view_lift. Qed.
Lemma notified_view s:view(notified s)=SourceParallelRefinedNotificationTransport.wake_all_state(view s).
Proof. apply view_lift. Qed.
Lemma stopped_ref s raw next:ref(stopped s raw next)=raw.
Proof. reflexivity. Qed.
Lemma mutexed_ref s raw next:ref(mutexed s raw next)=ref s.
Proof. reflexivity. Qed.
Lemma notified_ref s:ref(notified s)=ref s.
Proof. reflexivity. Qed.

Inductive Step:State->nat->State->Prop:=
 |invoke_set:forall s raw,pc s=SetBegin->H.invoke bool unit 0(H.Swap true)(ref s)=Some raw->
   Step s 0(stopped s raw SetPending)
 |blocked_set:forall s raw,pc s=SetPending->P.tick 0(ref s)=Some(raw,P.Silent)->
   Step s 0(stopped s raw SetPending)
 |exchanged_set:forall s raw old,pc s=SetPending->P.tick 0(ref s)=Some(raw,P.Swapped 0 old true)->
   Step s 0(stopped s raw LockBegin)
 |request:forall s raw,pc s=LockBegin->M.begin 0(mutex s)=Some raw->
   Step s 0(mutexed s raw LockPending)
 |acquire:forall s raw,pc s=LockPending->M.acquire 0(mutex s)=Some raw->
   Step s 0(mutexed s raw Unlock)
 |unlock:forall s raw,pc s=Unlock->M.unlock 0(mutex s)=Some raw->
   Step s 0(mutexed s raw NotifyAll)
 |notify_all:forall s,pc s=NotifyAll->Step s 0(notified s)
 |worker:forall s actor out,actor<>0->R.Step(view s)actor out->Step s actor(lift s out(pc s)).
Inductive Runs:State->list nat->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s actor mid actors out,Step s actor mid->Runs mid actors out->Runs s(actor::actors)out.

Theorem step_resources before actor after:Step before actor after->
 resolveAll after=resolveAll before /\ site after=site before /\
 origins after=origins before /\ drainRef after=drainRef before /\ prefixMain after=prefixMain before.
Proof.
 intro Run;destruct Run as
 [s raw At Invoke|s raw At Tick|s raw old At Tick|s raw At Request|s raw At Acquire|
 s raw At UnlockCall|s At|s actor out Nonzero Actual];try(repeat split;reflexivity).
 destruct(R.step_resources _ _ _ Actual)as[Origins[Drain Main]];repeat split;try reflexivity;assumption.
Qed.
Theorem worker_main_absent s actor out:tasks s 0=None->actor<>0->R.Step(view s)actor out->
 tasks(lift s out(pc s))0=None.
Proof.
 intros Absent Nonzero Actual;change(R.tasks out 0=None).
 rewrite(R.step_other _ _ _ Actual 0 ltac:(congruence));exact Absent.
Qed.
Theorem reference_projection before actor after:Step before actor after->
 ref after=ref before \/ exists event,H.Step bool unit(ref before)event(ref after).
Proof.
 intro Run;destruct Run as
 [s raw At Invoke|s raw At Tick|s raw old At Tick|s raw At Request|s raw At Acquire|
 s raw At UnlockCall|s At|s actor out Nonzero Actual].
 - right;exists P.Silent;eapply H.call;exact Invoke.
 - right;exists P.Silent;eapply H.advance;exact Tick.
 - right;exists(P.Swapped 0 old true);eapply H.advance;exact Tick.
 - left;reflexivity.
 - left;reflexivity.
 - left;reflexivity.
 - left;reflexivity.
 - unfold ref;rewrite view_lift;exact(S.projection _ _ _ Actual).
Qed.
Theorem reference_history before actors after:Runs before actors after->
 exists events,H.Runs bool unit(ref before)events(ref after).
Proof.
 intro Run;induction Run as[s|s actor mid actors out First Rest IH].
 - exists[];constructor.
 - destruct IH as[events Tail];destruct(reference_projection _ _ _ First)as[Same|[event Actual]].
   + exists events;rewrite<-Same;exact Tail.
   + exists(event::events);eapply H.more;[exact Actual|exact Tail].
Qed.
Theorem reference_observations before actors after value:Runs before actors after->P.Good value(ref before)->
 exists events last,H.Runs bool unit(ref before)events(ref after) /\
 H.Observations bool unit value events last /\ P.Good last(ref after).
Proof.
 intros Run Good;destruct(reference_history _ _ _ Run)as[events Actual].
 destruct(H.trace bool unit value(ref before)events(ref after)Actual Good)as[last[Observed After]].
 exists events,last;split;[exact Actual|split;assumption].
Qed.
End SourceParallelWorkerStopSuffix.
Print Assumptions SourceParallelWorkerStopSuffix.reference_history.
Print Assumptions SourceParallelWorkerStopSuffix.reference_observations.
