(** Source-only stop-reference slice of the refined all-actor invariant.
    Actual Get-pending PCs fit Get; every other allocated or absent actor
    is available. The exact sixteen frozen refined rules preserve this
    classifier. Initialization is derived from actual old worker history.
    This is NOT queue/count/mutex/notifier global preservation or a
    complete worker execution theorem. No old source is changed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelWorkerClaimMachine SourceParallelWorkerStopAvailability
 SourceParallelWorkerRefinedFoundation SourceParallelHeldEntryRuntime
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefGetCall
 SourceTypedRefAwait SourceTypedRefThreadFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRefinedStopInvariant.
Module W:=SourceParallelWorkerClaimMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module R:=SourceParallelWorkerRefinedFoundation.
Module HE:=SourceParallelHeldEntryRuntime.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module G:=SourceTypedRefGetCall.
Module A:=SourceTypedRefAwait.
Definition Fits raw actor:=A.Fits bool unit(A.Get bool unit)(P.threads raw actor).
Definition pending pc:=match pc with
 |R.Legacy(W.StopWaiting _ _ _)|R.Idle _ _ _ R.LockedStopPending=>true|_=>false end.
Definition busy(table:nat->option R.Task)actor:=match table actor with
 |Some t=>pending(R.taskPC t)|None=>false end.
Definition Required(need:bool)raw actor:=if need then Fits raw actor else G.Available bool unit actor raw.
Definition Invariant s:=forall actor,Required(busy(R.tasks s)actor)(R.ref s)actor.
Lemma pending_true pc:R.StopPending pc->pending pc=true.
Proof. destruct pc as[pc|timing low high pc];destruct pc;cbn[R.StopPending pending];intro Pending;try contradiction;reflexivity. Qed.
Lemma required_frame need before after actor:
 P.threads after actor=P.threads before actor->Required need before actor->Required need after actor.
Proof. intro Same;unfold Required,Fits,G.Available;rewrite Same;exact(fun Before=>Before). Qed.
Lemma busy_same table actor t:busy(R.put table actor t)actor=pending(R.taskPC t).
Proof. unfold busy,R.put;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma busy_other table actor t observer:observer<>actor->busy(R.put table actor t)observer=busy table observer.
Proof. intro Different;unfold busy,R.put;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma common_frame s runtime:R.ref(R.common_changed s runtime)=R.ref s->Invariant s->Invariant(R.common_changed s runtime).
Proof. intros Same Before actor;change(Required(busy(R.tasks s)actor)(R.ref(R.common_changed s runtime))actor);rewrite Same;apply Before. Qed.
Lemma updated s actor t runtime:
 Invariant s->Required(pending(R.taskPC t))(R.ref(R.updated s actor t runtime))actor->
 (forall observer,observer<>actor->P.threads(R.ref(R.updated s actor t runtime))observer=P.threads(R.ref s)observer)->
 Invariant(R.updated s actor t runtime).
Proof.
 intros Before Own Frame observer;change(Required(busy(R.put(R.tasks s)actor t)observer)(R.ref(R.updated s actor t runtime))observer).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite busy_same;exact Own.
 - rewrite busy_other by exact Different;eapply required_frame;[apply Frame;exact Different|apply Before].
Qed.
Lemma unchanged_kind s actor old next runtime:
 R.tasks s actor=Some old->Invariant s->pending(R.taskPC old)=pending(R.taskPC next)->
 R.ref(R.updated s actor next runtime)=R.ref s->Invariant(R.updated s actor next runtime).
Proof.
 intros At Before Kind Ref;apply updated;[exact Before| |intros;rewrite Ref;reflexivity].
 rewrite Ref,<-Kind;pose proof(Before actor)as Own;unfold busy in Own;rewrite At in Own;exact Own.
Qed.
Lemma invoked s actor t runtime raw:
 Invariant s->pending(R.taskPC t)=true->H.invoke bool unit actor H.Get(R.ref s)=Some raw->
 R.ref(R.updated s actor t runtime)=raw->Invariant(R.updated s actor t runtime).
Proof.
 intros Before Pending Invoke Ref;apply updated;[exact Before| |intros observer Different].
 - rewrite Pending,Ref;unfold Required,Fits;eapply A.invoked;exact Invoke.
 - rewrite Ref;eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
Qed.
Lemma returned s actor t runtime answer:
 Invariant s->pending(R.taskPC t)=false->
 P.threads(R.ref(R.updated s actor t runtime))actor=P.Returned(inl answer)->
 (forall observer,observer<>actor->P.threads(R.ref(R.updated s actor t runtime))observer=P.threads(R.ref s)observer)->
 Invariant(R.updated s actor t runtime).
Proof.
 intros Before NotPending Reply Frame;apply updated;[exact Before| |exact Frame].
 rewrite NotPending;right;exists(inl answer);exact Reply.
Qed.
Lemma tick s actor t raw event:
 R.tasks s actor=Some t->R.StopPending(R.taskPC t)->P.tick actor(R.ref s)=Some(raw,event)->
 Invariant s->Invariant(R.common_changed s(W.stopped(R.common s)raw)).
Proof.
 intros At Pending Tick Before observer.
 change(Required(busy(R.tasks s)observer)raw observer).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;unfold busy;rewrite At,(pending_true _ Pending);unfold Required,Fits.
   eapply A.ticked;[|exact Tick].
   pose proof(Before actor)as Own;unfold busy in Own;rewrite At,(pending_true _ Pending)in Own;exact Own.
 - eapply required_frame;[eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different]|apply Before].
Qed.

Theorem preserved_step before actor after:R.Step before actor after->Invariant before->Invariant after.
Proof.
 intro Run;destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At Returned Request
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor t raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor t raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At Returned FalseReply Count Inactive Wait
 |s actor birth timing low high value At Nonzero Returned FalseReply Count
 |s actor birth timing low high previous released At Returned Inactive Unlock
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];intro Before.
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply invoked with(s:=s);[exact Before|reflexivity|exact Invoke|reflexivity].
 - eapply tick with(s:=s);[exact At|exact Pending|exact Tick|exact Before].
 - eapply returned with(s:=s)(answer:=true);[exact Before|reflexivity|exact TrueReply|intros;reflexivity].
 - eapply returned with(s:=s)(answer:=false);[exact Before|reflexivity|exact(proj1 Entry)|intros;reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - apply common_frame with(s:=s);[reflexivity|exact Before].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind with(s:=s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply invoked with(s:=s);[exact Before|reflexivity|exact Invoke|reflexivity].
 - eapply returned with(s:=s)(answer:=answer);[exact Before|destruct answer;reflexivity|exact Reply|intros;reflexivity].
Qed.
Theorem preserved before actors after:R.Runs before actors after->Invariant before->Invariant after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply preserved_step;eassumption]. Qed.

(** Pending fits in the OLD machine cannot be inferred merely from its
    generic H.history, which erases the request. Check the actual old stop
    invocation/tick constructors instead; all other targets are nonpending. *)
Definition OldFits s:=forall actor,S.busy(W.workers s)actor=true->Fits(S.reference s)actor.
Lemma old_nonpending s actor t runtime:
 OldFits s->S.expected(W.workerPC t)=false->S.reference(W.updated s actor t runtime)=S.reference s->
 OldFits(W.updated s actor t runtime).
Proof.
 intros Before NotPending Ref observer Pending;rewrite Ref.
 change(S.busy(W.put(W.workers s)actor t)observer=true)in Pending.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite S.busy_same,NotPending in Pending;discriminate.
 - apply Before;rewrite S.busy_other in Pending by exact Different;exact Pending.
Qed.
Lemma old_pending s actor birth timing low high runtime:
 OldFits s->Fits(S.reference(W.updated s actor(W.task birth(W.StopWaiting timing low high))runtime))actor->
 (forall observer,observer<>actor->
  P.threads(S.reference(W.updated s actor(W.task birth(W.StopWaiting timing low high))runtime))observer=
  P.threads(S.reference s)observer)->
 OldFits(W.updated s actor(W.task birth(W.StopWaiting timing low high))runtime).
Proof.
 intros Before Own Frame observer Pending.
 change(S.busy(W.put(W.workers s)actor(W.task birth(W.StopWaiting timing low high)))observer=true)in Pending.
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;exact Own.
 - unfold Fits;rewrite Frame by exact Different;apply Before.
   rewrite S.busy_other in Pending by exact Different;exact Pending.
Qed.

Section OldProgram.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Theorem old_step before actor after:W.Step ds hash base gate jobs sharedId noMark before actor after->
 OldFits before->OldFits after.
Proof.
 intro Run;destruct Run as[s time At|s time lane handles At Inside|s time handles At|
 s actor birth timing key low high At|s actor birth timing low high At|
 s actor birth timing cont low high key At Missing|
 s actor birth timing cont low high key next At Free Physical|
 s actor birth timing cont low high key next At Pending Physical|
 s actor birth timing cont low high key cell answer At Pending Cell Reply|
 s actor birth timing cont low high key answer At|
 s actor birth timing low high raw At Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high answer At Reply|
 s actor birth timing low high previous At Returned Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At Returned|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key At Reply|
 s actor birth timing low high key local cell next At Inside Take Cell Request|
 s actor birth timing low high key At Outside Empty|
 s actor birth timing low high key cell next event At Cell Tick|
 s actor birth timing low high key cell next index answer At Cell Reply];intro Before.
 - exact Before.
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - exact Before.
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|destruct answer;reflexivity|reflexivity].
 - apply old_pending with(s:=s);[exact Before| |intros observer Different].
   + unfold Fits;eapply A.invoked;exact Invoke.
   + eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
 - apply old_pending with(s:=s);[exact Before| |intros observer Different].
   + unfold Fits;eapply A.ticked;[|exact Tick].
     apply Before;unfold S.busy;rewrite At;reflexivity.
   + eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different].
 - eapply old_nonpending with(s:=s);[exact Before|destruct answer;reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|destruct answer;reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|reflexivity|reflexivity].
 - eapply old_nonpending with(s:=s);[exact Before|destruct answer;reflexivity|reflexivity].
Qed.
Theorem old_history before actors after:W.Runs ds hash base gate jobs sharedId noMark before actors after->
 OldFits before->OldFits after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply old_step;eassumption]. Qed.
Theorem old_initialized stride programs actors after:
 W.Runs ds hash base gate jobs sharedId noMark(W.initial ds hash base gate jobs stride programs)actors after->OldFits after.
Proof. intro Run;eapply old_history;[exact Run|intros actor Pending;discriminate]. Qed.
Lemma embedded_busy s actor:busy(R.tasks(R.embed s))actor=S.busy(W.workers s)actor.
Proof.
 unfold busy,R.embed,R.tasks,S.busy;destruct(W.workers s actor)as[[birth pc]|];[destruct pc|];reflexivity.
Qed.
Theorem embedded_initialized stride programs actors after:
 W.Runs ds hash base gate jobs sharedId noMark(W.initial ds hash base gate jobs stride programs)actors after->Invariant(R.embed after).
Proof.
 intro History;unfold Invariant;intro actor;rewrite embedded_busy.
 change(Required(S.busy(W.workers after)actor)(S.reference after)actor).
 destruct(S.busy(W.workers after)actor)eqn:Pending;unfold Required.
 - exact(old_initialized stride programs actors after History actor Pending).
 - exact(S.reachable ds hash base gate jobs sharedId noMark stride programs actors after History actor Pending).
Qed.
End OldProgram.

(** The physical history is derived from exact reference setters. Good
    follows from H.trace; neither it nor a final reference value is a
    transition premise. This does not establish the other global resources. *)
Theorem projection before actor after:R.Step before actor after->
 R.ref after=R.ref before \/ exists event,H.Step bool unit(R.ref before)event(R.ref after).
Proof.
 intro Run;destruct Run;try(left;reflexivity);right.
 - exists P.Silent;eapply H.call;eassumption.
 - exists event;eapply H.advance;eassumption.
 - exists P.Silent;eapply H.call;eassumption.
Qed.
Theorem reference_history before actors after:R.Runs before actors after->
 exists events,H.Runs bool unit(R.ref before)events(R.ref after).
Proof.
 intro Run;induction Run as[s|s actor mid actors out First Rest IH].
 - exists[];constructor.
 - destruct IH as[events Tail];destruct(projection s actor mid First)as[Same|[event Actual]].
   + exists events;rewrite<-Same;exact Tail.
   + exists(event::events);eapply H.more;[exact Actual|exact Tail].
Qed.
Theorem good_history before actors after value:R.Runs before actors after->P.Good value(R.ref before)->
 exists last,P.Good last(R.ref after).
Proof.
 intros Run Good;destruct(reference_history before actors after Run)as[events Actual].
 destruct(H.trace bool unit value(R.ref before)events(R.ref after)Actual Good)as[last[Observed After]].
 exists last;exact After.
Qed.
Section Initialized.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Theorem initialized_history stride programs oldActors boundary actors after:
 W.Runs ds hash base gate jobs sharedId noMark(W.initial ds hash base gate jobs stride programs)oldActors boundary->
 R.Runs(R.embed boundary)actors after->
 Invariant after /\ exists value,P.Good value(R.ref after).
Proof.
 intros Prefix Run;split.
 - eapply preserved;[exact Run|exact(embedded_initialized ds hash base gate jobs sharedId noMark stride programs oldActors boundary Prefix)].
 - destruct(S.reference_good ds hash base gate jobs sharedId noMark stride programs oldActors boundary Prefix)as[value Good].
   eapply good_history;[exact Run|exact Good].
Qed.
End Initialized.
End SourceParallelRefinedStopInvariant.
Print Assumptions SourceParallelRefinedStopInvariant.preserved_step.
Print Assumptions SourceParallelRefinedStopInvariant.embedded_initialized.
Print Assumptions SourceParallelRefinedStopInvariant.initialized_history.
