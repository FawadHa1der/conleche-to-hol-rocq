(** Source-only state/table transport, not source-selected notification.
    Sleeping task discrimination is derived from the frozen TaskFit.
    Every physical wake has its corresponding authoritative task update;
    notifyAll updates ALL sleepers pointwise. No new Step, provider/main
    PC, old worker recurrence, native wake or fairness claim is introduced.
    The old held-entry/C.Step gap is not changed by these algebraic facts.
    Compilation and kernel acceptance remain pending. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceParallelWorkerRefinedFoundation
 SourceParallelRefinedQueueCountInvariant SourceParallelRefinedStopInvariant
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine SourceParallelInstallBody
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourceSchedulerQueueActorNotificationTransport
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorCallerProtocol
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceSchedulerMutexCallerFrames SourceSchedulerMutexFinite
 SourceDeferredCallerProgram SourceTypedRefProtocol SourceDeferredTreeModifyOnly.
Unset Implicit Arguments.
Module SourceParallelRefinedNotificationTransport.
Module R:=SourceParallelWorkerRefinedFoundation.
Module G:=SourceParallelRefinedQueueCountInvariant.
Module S:=SourceParallelRefinedStopInvariant.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module Body:=SourceParallelInstallBody.
Module PS:=SourcePromiseCallerScheduler.
Module Fine:=SourcePromiseFineSchedulerExecution.
Module NT:=SourceSchedulerQueueActorNotificationTransport.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module CP:=SourceSchedulerQueueActorCallerProtocol.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Raw:=SourceSchedulerRawDeferredState.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module M:=SourceSchedulerMutex.
Module MF:=SourceSchedulerMutexCallerFrames.
Module FM:=SourceSchedulerMutexFinite.
Module TO:=SourceDeferredTreeModifyOnly.
Definition Packet:=R.Packet.

Definition wake_task(t:R.Task):=match R.taskPC t with
 |R.Idle timing low high R.Sleeping=>R.task(R.origin t)(R.Idle timing low high R.Reacquiring)
 |_=>t end.
Definition wake_one_table(table:nat->option R.Task)sleeper actor:=
 if actor=?sleeper then option_map wake_task(table actor)else table actor.
Definition wake_all_table(table:nat->option R.Task)actor:=option_map wake_task(table actor).
Definition transport(s:R.State)table mutex:=R.state(R.mutex_common s mutex)table
 (R.origins s)(R.drainRef s)(R.mainPC s).
Definition wake_one_state s sleeper mutex:=transport s(wake_one_table(R.tasks s)sleeper)mutex.
Definition wake_all_state s:=transport s(wake_all_table(R.tasks s))(M.notify_all(R.mutex s)).
Definition body(s:R.State):=Fine.body(PS.shared(C.caller W.Value(R.common s))).

Lemma transport_queue s table mutex:
 R.queue(transport s table mutex)=IM.apply_mutex Packet(R.queue s)mutex.
Proof. reflexivity. Qed.
Lemma transport_mutex s table mutex:R.mutex(transport s table mutex)=mutex.
Proof. reflexivity. Qed.
Lemma transport_stop s table mutex:R.ref(transport s table mutex)=R.ref s.
Proof. reflexivity. Qed.
Lemma wake_one_same table sleeper:wake_one_table table sleeper sleeper=option_map wake_task(table sleeper).
Proof. unfold wake_one_table;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma wake_one_other table sleeper observer:observer<>sleeper->wake_one_table table sleeper observer=table observer.
Proof. intro Different;unfold wake_one_table;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.

Lemma ordinary_awake s actor:CP.Valid Packet actor(R.queue s)->M.threads(R.mutex s)actor<>M.Sleeping.
Proof.
 intro Valid;pose proof(MP.not_sleeping Packet actor(Q.caller Packet actor(R.queue s))Valid)as Awake.
 rewrite Q.shared_caller in Awake;exact Awake.
Qed.
Lemma task_sleeping s actor:G.TaskFit s actor->M.threads(R.mutex s)actor=M.Sleeping->
 exists birth timing low high,R.tasks s actor=Some(R.task birth(R.Idle timing low high R.Sleeping)).
Proof.
 unfold G.TaskFit;destruct(R.tasks s actor)as[[birth pc]|]eqn:At;intros Fit Sleeping.
 - cbn[R.taskPC]in Fit;destruct pc as[old|timing low high idle].
   + destruct old;cbn[G.PCFit]in Fit;
     try solve[destruct Fit as[Returned[Phase|Phase]];rewrite Phase in Sleeping;discriminate].
     exfalso;exact(ordinary_awake s actor Fit Sleeping).
   + destruct idle;cbn[G.PCFit G.IdleFit]in Fit.
     * destruct Fit as[Returned[Phase|Phase]];rewrite Phase in Sleeping;discriminate.
     * destruct Fit as[Returned Phase];rewrite Phase in Sleeping;discriminate.
     * destruct Fit as[Returned[Phase Rest]];rewrite Phase in Sleeping;discriminate.
     * destruct Fit as[Returned[Phase Rest]];rewrite Phase in Sleeping;discriminate.
     * destruct Fit as[Local[[Phase Rest] Read]];rewrite Phase in Sleeping;discriminate.
     * destruct Fit as[Returned[Phase Rest]];rewrite Phase in Sleeping;discriminate.
     * exists birth,timing,low,high;reflexivity.
     * destruct Fit as[Returned Phase];rewrite Phase in Sleeping;discriminate.
 - destruct Fit as[Returned[Phase|Phase]];rewrite Phase in Sleeping;discriminate.
Qed.

Theorem sleeping_iff hash base gate ds jobs s actor:G.Invariant hash base gate ds jobs s->
 (M.threads(R.mutex s)actor=M.Sleeping<->exists birth timing low high,
  R.tasks s actor=Some(R.task birth(R.Idle timing low high R.Sleeping))).
Proof.
 intro Before;split;[apply task_sleeping;exact(proj2 Before actor)|].
 intros[birth[timing[low[high At]]]];exact(proj2(G.task_at s actor _ At(proj2 Before actor))).
Qed.

Lemma wake_task_awake s actor t:R.tasks s actor=Some t->G.TaskFit s actor->
 M.threads(R.mutex s)actor<>M.Sleeping->wake_task t=t.
Proof.
 intros At Fit Awake;pose proof(G.task_at s actor t At Fit)as Selected.
 destruct t as[birth pc];cbn[R.taskPC]in Selected;destruct pc as[old|timing low high idle];[reflexivity|].
 destruct idle;try reflexivity;exfalso;apply Awake;exact(proj2 Selected).
Qed.
Lemma all_table_awake s actor:G.TaskFit s actor->M.threads(R.mutex s)actor<>M.Sleeping->
 wake_all_table(R.tasks s)actor=R.tasks s actor.
Proof.
 intros Fit Awake;unfold wake_all_table;destruct(R.tasks s actor)as[t|]eqn:At;[|reflexivity].
 cbn[option_map];rewrite(wake_task_awake s actor t At Fit Awake);reflexivity.
Qed.
Lemma wake_raw s sleeper mutex:M.wake sleeper s=Some mutex->
 M.threads s sleeper=M.Sleeping /\ mutex=M.local s sleeper M.Reacquiring.
Proof.
 unfold M.wake;destruct(M.threads s sleeper)eqn:At;try discriminate.
 intro Call;injection Call as Equal;subst mutex;split;reflexivity.
Qed.
Lemma wake_owner s sleeper mutex:M.wake sleeper s=Some mutex->M.owner mutex=M.owner s.
Proof. intro Call;rewrite(proj2(wake_raw s sleeper mutex Call));reflexivity. Qed.
Lemma wake_selected s sleeper mutex:M.wake sleeper s=Some mutex->M.threads mutex sleeper=M.Reacquiring.
Proof. intro Call;rewrite(proj2(wake_raw s sleeper mutex Call));cbn[M.local M.threads];apply M.same. Qed.
Lemma wake_other s sleeper mutex observer:M.wake sleeper s=Some mutex->observer<>sleeper->
 M.threads mutex observer=M.threads s observer.
Proof. intros Call Different;rewrite(proj2(wake_raw s sleeper mutex Call));cbn[M.local M.threads];apply M.other;exact Different. Qed.

Theorem wake_one_tasks hash base gate ds jobs s sleeper mutex:
 G.Invariant hash base gate ds jobs s->M.wake sleeper(R.mutex s)=Some mutex->
 exists birth timing low high,
 R.tasks s sleeper=Some(R.task birth(R.Idle timing low high R.Sleeping)) /\
 R.tasks(wake_one_state s sleeper mutex)sleeper=Some(R.task birth(R.Idle timing low high R.Reacquiring)) /\
 M.owner(R.mutex(wake_one_state s sleeper mutex))=M.owner(R.mutex s) /\
 M.threads(R.mutex(wake_one_state s sleeper mutex))sleeper=M.Reacquiring /\
 forall observer,observer<>sleeper->R.tasks(wake_one_state s sleeper mutex)observer=R.tasks s observer.
Proof.
 intros Before Wake.
 destruct(task_sleeping s sleeper(proj2 Before sleeper)(proj1(wake_raw(R.mutex s)sleeper mutex Wake)))
 as[birth[timing[low[high At]]]].
 exists birth,timing,low,high;split;[exact At|split].
 - change(wake_one_table(R.tasks s)sleeper sleeper=Some(R.task birth(R.Idle timing low high R.Reacquiring)));rewrite wake_one_same,At;reflexivity.
 - split;[exact(wake_owner(R.mutex s)sleeper mutex Wake)|split;[exact(wake_selected(R.mutex s)sleeper mutex Wake)|]].
   intros observer Different;apply wake_one_other;exact Different.
Qed.

Lemma all_selected s actor birth timing low high:
 R.tasks s actor=Some(R.task birth(R.Idle timing low high R.Sleeping))->
 R.tasks(wake_all_state s)actor=Some(R.task birth(R.Idle timing low high R.Reacquiring)).
Proof. intro At;change(option_map wake_task(R.tasks s actor)=Some(R.task birth(R.Idle timing low high R.Reacquiring)));rewrite At;reflexivity. Qed.
Lemma all_physical_awake mutex actor:M.threads(M.notify_all mutex)actor<>M.Sleeping.
Proof. cbn[M.notify_all M.threads];destruct(M.threads mutex actor);discriminate. Qed.
Lemma all_tasks_awake s actor birth timing low high:
 R.tasks(wake_all_state s)actor<>Some(R.task birth(R.Idle timing low high R.Sleeping)).
Proof.
 change(option_map wake_task(R.tasks s actor)<>Some(R.task birth(R.Idle timing low high R.Sleeping)));destruct(R.tasks s actor)as[[oldbirth pc]|];[|discriminate].
 destruct pc as[old|timing' low' high' idle];[discriminate|];destruct idle;discriminate.
Qed.
Theorem wake_all_tasks hash base gate ds jobs s:G.Invariant hash base gate ds jobs s->
 (forall actor birth timing low high,
  R.tasks s actor=Some(R.task birth(R.Idle timing low high R.Sleeping))->
  R.tasks(wake_all_state s)actor=Some(R.task birth(R.Idle timing low high R.Reacquiring))) /\
 (forall actor,M.threads(R.mutex s)actor<>M.Sleeping->R.tasks(wake_all_state s)actor=R.tasks s actor) /\
 (forall actor,M.threads(R.mutex(wake_all_state s))actor<>M.Sleeping) /\
 (forall actor birth timing low high,R.tasks(wake_all_state s)actor<>Some(R.task birth(R.Idle timing low high R.Sleeping))) /\
 M.owner(R.mutex(wake_all_state s))=M.owner(R.mutex s).
Proof.
 intro Before;split;[exact(all_selected s)|split].
 - intros actor Awake;apply all_table_awake;[exact(proj2 Before actor)|exact Awake].
 - split;[apply all_physical_awake|split;[apply all_tasks_awake|reflexivity]].
Qed.

(** Every listed frame is a concrete setter equation. In particular the
    outer stop and separate commit mutex/waiting state are NOT the queue's
    count reference or scheduler mutex. *)
Definition Frames(before after:R.State):=
 (forall actor,Q.actors Packet(R.queue after)actor=Q.actors Packet(R.queue before)actor) /\
 Raw.routing Packet(Q.shared Packet(R.queue after))=Raw.routing Packet(Q.shared Packet(R.queue before)) /\
 N.tree_ref(X.raw Packet(R.queue after))=N.tree_ref(X.raw Packet(R.queue before)) /\
 N.count_ref(X.raw Packet(R.queue after))=N.count_ref(X.raw Packet(R.queue before)) /\
 K.queue(N.control(X.raw Packet(R.queue after)))=K.queue(N.control(X.raw Packet(R.queue before))) /\
 K.active(N.control(X.raw Packet(R.queue after)))=K.active(N.control(X.raw Packet(R.queue before))) /\
 Raw.transaction Packet(Q.shared Packet(R.queue after))=Raw.transaction Packet(Q.shared Packet(R.queue before)) /\
 R.ref after=R.ref before /\ Body.waiting(body after)=Body.waiting(body before) /\
 Body.mutex(body after)=Body.mutex(body before) /\ Body.promises(body after)=Body.promises(body before) /\
 Fine.workers(PS.shared(C.caller W.Value(R.common after)))=Fine.workers(PS.shared(C.caller W.Value(R.common before))) /\
 PS.pending(C.caller W.Value(R.common after))=PS.pending(C.caller W.Value(R.common before)) /\
 C.live W.Value(R.common after)=C.live W.Value(R.common before) /\
 C.self W.Value(R.common after)=C.self W.Value(R.common before) /\
 C.counters W.Value(R.common after)=C.counters W.Value(R.common before) /\
 R.origins after=R.origins before /\ R.drainRef after=R.drainRef before /\ R.mainPC after=R.mainPC before.
Theorem notification_frames s table mutex:Frames s(transport s table mutex).
Proof. repeat split;try(intro actor);reflexivity. Qed.

Lemma awake_frame s table mutex actor:M.threads mutex actor=M.threads(R.mutex s)actor->
 G.ActorFrame s(transport s table mutex)actor.
Proof. intro Phase;eapply G.mutex_frame;[reflexivity|exact Phase|reflexivity]. Qed.

Lemma core_wake hash base gate ds jobs s table sleeper mutex:
 G.Core hash base gate ds jobs s->M.wake sleeper(R.mutex s)=Some mutex->
 G.Core hash base gate ds jobs(transport s table mutex).
Proof.
 intros[Good[Quiet[Only Finite]]]Wake.
 destruct(NT.wake_preserved Packet hash base gate ds jobs(R.queue s)sleeper mutex Good Quiet Wake)as[After Ready].
 split;[exact After|split;[exact Ready|split;[exact Only|]]].
 change(FM.Good mutex);eapply FM.one;[eapply M.notify_one;exact Wake|exact Finite].
Qed.
Lemma core_all hash base gate ds jobs s:
 G.Core hash base gate ds jobs s->G.Core hash base gate ds jobs(wake_all_state s).
Proof.
 intros[Good[Quiet[Only Finite]]].
 destruct(NT.notify_all_preserved Packet hash base gate ds jobs(R.queue s)Good Quiet)as[After Ready].
 split;[exact After|split;[exact Ready|split;[exact Only|]]].
 change(FM.Good(M.notify_all(R.mutex s)));eapply FM.one;[apply M.notify_everyone|exact Finite].
Qed.
Theorem wake_one_invariant hash base gate ds jobs s sleeper mutex:
 G.Invariant hash base gate ds jobs s->M.wake sleeper(R.mutex s)=Some mutex->
 G.Invariant hash base gate ds jobs(wake_one_state s sleeper mutex).
Proof.
 intros Before Wake;split;[eapply core_wake;[exact(proj1 Before)|exact Wake]|intro observer].
 destruct(Nat.eq_dec observer sleeper)as[Same|Different].
 - subst observer.
   destruct(wake_one_tasks hash base gate ds jobs s sleeper mutex Before Wake)
   as[birth[timing[low[high[At[After[Owner[Phase Others]]]]]]]].
   pose proof(G.task_at s sleeper _ At(proj2 Before sleeper))as Fit.
   unfold G.TaskFit;rewrite After;cbn[G.PCFit G.IdleFit R.taskPC];split.
   + destruct(proj1 Fit)as[answer Returned];exists answer;exact Returned.
   + exact Phase.
 - eapply G.task_frame.
   + apply wake_one_other;exact Different.
   + apply awake_frame;eapply wake_other;[exact Wake|exact Different].
   + exact(proj2 Before observer).
Qed.
Theorem wake_all_invariant hash base gate ds jobs s:
 G.Invariant hash base gate ds jobs s->G.Invariant hash base gate ds jobs(wake_all_state s).
Proof.
 intro Before;split;[apply core_all;exact(proj1 Before)|intro actor].
 assert(Choice:{M.threads(R.mutex s)actor=M.Sleeping}+{M.threads(R.mutex s)actor<>M.Sleeping})by decide equality.
 destruct Choice as[Sleeping|Awake].
 - destruct(task_sleeping s actor(proj2 Before actor)Sleeping)as[birth[timing[low[high At]]]].
   pose proof(G.task_at s actor _ At(proj2 Before actor))as Fit.
   unfold G.TaskFit;rewrite(all_selected s actor birth timing low high At);cbn[G.PCFit G.IdleFit R.taskPC];split.
   + destruct(proj1 Fit)as[answer Returned];exists answer;exact Returned.
   + change(M.threads(M.notify_all(R.mutex s))actor=M.Reacquiring).
     cbn[M.notify_all M.threads];rewrite Sleeping;reflexivity.
 - eapply G.task_frame.
   + apply all_table_awake;[exact(proj2 Before actor)|exact Awake].
   + apply awake_frame;apply MF.notified_all;exact Awake.
   + exact(proj2 Before actor).
Qed.

Lemma wake_pending t:S.pending(R.taskPC(wake_task t))=S.pending(R.taskPC t).
Proof. destruct t as[birth pc];destruct pc as[old|timing low high idle];[reflexivity|destruct idle;reflexivity]. Qed.
Lemma one_busy table sleeper actor:S.busy(wake_one_table table sleeper)actor=S.busy table actor.
Proof.
 unfold S.busy,wake_one_table;destruct(actor=?sleeper);[|reflexivity].
 destruct(table actor)as[t|];[cbn[option_map];apply wake_pending|reflexivity].
Qed.
Lemma all_busy table actor:S.busy(wake_all_table table)actor=S.busy table actor.
Proof. unfold S.busy,wake_all_table;destruct(table actor)as[t|];[cbn[option_map];apply wake_pending|reflexivity]. Qed.
Theorem stop_fit_transport s:S.Invariant s->
 (forall sleeper mutex,S.Invariant(wake_one_state s sleeper mutex)) /\ S.Invariant(wake_all_state s).
Proof.
 intro Before;split.
 - intros sleeper mutex actor.
   change(S.Required(S.busy(wake_one_table(R.tasks s)sleeper)actor)(R.ref s)actor).
   rewrite one_busy;exact(Before actor).
 - intro actor;change(S.Required(S.busy(wake_all_table(R.tasks s))actor)(R.ref s)actor).
   rewrite all_busy;exact(Before actor).
Qed.

(** The empty branch gives only pointwise identity and consumes no source
    instruction here. A future real provider must consume its own Notify.
    The nonempty branch is a physical choice, not an authorized R.Step. *)
Theorem finite_notification_choice hash base gate ds jobs s:G.Invariant hash base gate ds jobs s->
 (exists sleeper mutex birth timing low high,
  M.wake sleeper(R.mutex s)=Some mutex /\
  R.tasks s sleeper=Some(R.task birth(R.Idle timing low high R.Sleeping)) /\
  R.tasks(wake_one_state s sleeper mutex)sleeper=Some(R.task birth(R.Idle timing low high R.Reacquiring)) /\
  G.Invariant hash base gate ds jobs(wake_one_state s sleeper mutex)) \/
 ((forall actor,M.threads(R.mutex s)actor<>M.Sleeping) /\
  (forall actor,R.tasks(wake_all_state s)actor=R.tasks s actor /\
    M.threads(R.mutex(wake_all_state s))actor=M.threads(R.mutex s)actor)).
Proof.
 intro Before;destruct(FM.notify(R.mutex s)(proj2(proj2(proj2(proj1 Before)))))as[[sleeper[mutex Wake]]|Empty].
 - destruct(wake_one_tasks hash base gate ds jobs s sleeper mutex Before Wake)
   as[birth[timing[low[high[At[After Rest]]]]]].
   left;exists sleeper,mutex,birth,timing,low,high;split;[exact Wake|split;[exact At|split;[exact After|]]].
   eapply wake_one_invariant;[exact Before|exact Wake].
 - right;split;[exact Empty|intro actor;split].
   + apply all_table_awake;[exact(proj2 Before actor)|exact(Empty actor)].
   + apply MF.notified_all;exact(Empty actor).
Qed.
End SourceParallelRefinedNotificationTransport.
Print Assumptions SourceParallelRefinedNotificationTransport.sleeping_iff.
Print Assumptions SourceParallelRefinedNotificationTransport.wake_one_invariant.
Print Assumptions SourceParallelRefinedNotificationTransport.wake_all_invariant.
Print Assumptions SourceParallelRefinedNotificationTransport.stop_fit_transport.
Print Assumptions SourceParallelRefinedNotificationTransport.finite_notification_choice.
