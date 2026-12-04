(** Source-only generalized worker stop-reference facts. Main actor zero
    may be WaitingSwap true; only nonzero workers have the old task-indexed
    Get/Available classifier. No old all-actor stop invariant is assumed.
    These are facts about the exact frozen sixteen rules, not new steps. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceParallelWorkerRefinedFoundation
 SourceParallelRefinedStopInvariant SourceParallelWorkerClaimMachine
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAwait
 SourceTypedRefGetCall SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceParallelRefinedStopWorkerFrames.
Module R:=SourceParallelWorkerRefinedFoundation.
Module S:=SourceParallelRefinedStopInvariant.
Module W:=SourceParallelWorkerClaimMachine.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module A:=SourceTypedRefAwait.
Module G:=SourceTypedRefGetCall.
Definition Workers(s:R.State):=forall observer,observer<>0->
 S.Required(S.busy(R.tasks s)observer)(R.ref s)observer.

Lemma common_frame s runtime:R.ref(R.common_changed s runtime)=R.ref s->
 Workers s->Workers(R.common_changed s runtime).
Proof. intros Same Before observer Nonzero;change(S.Required(S.busy(R.tasks s)observer)(R.ref(R.common_changed s runtime))observer);rewrite Same;exact(Before observer Nonzero). Qed.
Lemma updated s actor t runtime:Workers s->
 S.Required(S.pending(R.taskPC t))(R.ref(R.updated s actor t runtime))actor->
 (forall observer,observer<>actor->P.threads(R.ref(R.updated s actor t runtime))observer=P.threads(R.ref s)observer)->
 Workers(R.updated s actor t runtime).
Proof.
 intros Before Own Frame observer Nonzero.
 change(S.Required(S.busy(R.put(R.tasks s)actor t)observer)(R.ref(R.updated s actor t runtime))observer).
 destruct(Nat.eq_dec observer actor)as[Same|Different].
 - subst observer;rewrite S.busy_same;exact Own.
 - rewrite S.busy_other by exact Different;eapply S.required_frame;[exact(Frame observer Different)|exact(Before observer Nonzero)].
Qed.
Lemma unchanged_kind s actor old next runtime:actor<>0->R.tasks s actor=Some old->Workers s->
 S.pending(R.taskPC old)=S.pending(R.taskPC next)->R.ref(R.updated s actor next runtime)=R.ref s->
 Workers(R.updated s actor next runtime).
Proof.
 intros Nonzero At Before Kind Ref;apply updated;[exact Before| |intros;rewrite Ref;reflexivity].
 rewrite Ref,<-Kind;pose proof(Before actor Nonzero)as Own;unfold S.busy in Own;rewrite At in Own;exact Own.
Qed.
Lemma invoked s actor t runtime raw:Workers s->S.pending(R.taskPC t)=true->
 H.invoke bool unit actor H.Get(R.ref s)=Some raw->R.ref(R.updated s actor t runtime)=raw->
 Workers(R.updated s actor t runtime).
Proof.
 intros Before Pending Invoke Ref;apply updated;[exact Before| |intros observer Different].
 - rewrite Pending,Ref;unfold S.Required,S.Fits;eapply A.invoked;exact Invoke.
 - rewrite Ref;eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
Qed.
Lemma returned s actor t runtime answer:Workers s->S.pending(R.taskPC t)=false->
 P.threads(R.ref(R.updated s actor t runtime))actor=P.Returned(inl answer)->
 (forall observer,observer<>actor->P.threads(R.ref(R.updated s actor t runtime))observer=P.threads(R.ref s)observer)->
 Workers(R.updated s actor t runtime).
Proof.
 intros Before NotPending Reply Frame;apply updated;[exact Before| |exact Frame].
 rewrite NotPending;right;exists(inl answer);exact Reply.
Qed.
Lemma tick s actor t raw event:actor<>0->R.tasks s actor=Some t->R.StopPending(R.taskPC t)->
 P.tick actor(R.ref s)=Some(raw,event)->Workers s->Workers(R.common_changed s(W.stopped(R.common s)raw)).
Proof.
 intros Nonzero At Pending Tick Before observer OtherNonzero.
 change(S.Required(S.busy(R.tasks s)observer)raw observer).
 destruct(Nat.eq_dec observer actor)as[Same|Different].
 - subst observer;unfold S.busy;rewrite At,(S.pending_true _ Pending);unfold S.Required,S.Fits.
   eapply A.ticked;[|exact Tick].
   pose proof(Before actor Nonzero)as Own;unfold S.busy in Own;rewrite At,(S.pending_true _ Pending)in Own;exact Own.
 - eapply S.required_frame;[eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Different]|exact(Before observer OtherNonzero)].
Qed.

Theorem worker_classified before actor after:R.Step before actor after->actor<>0->Workers before->Workers after.
Proof.
 intro Run;destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At Returned Request
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor task raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor task raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At Returned FalseReply Count Inactive Wait
 |s actor birth timing low high value At Nonzero Returned FalseReply Count
 |s actor birth timing low high previous released At Returned Inactive Unlock
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];intros NonzeroActor Before.
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply invoked;[exact Before|reflexivity|exact Invoke|reflexivity].
 - eapply tick;[exact NonzeroActor|exact At|exact Pending|exact Tick|exact Before].
 - eapply returned;[exact Before|reflexivity|exact TrueReply|intros;reflexivity].
 - eapply returned;[exact Before|reflexivity|exact(proj1 Entry)|intros;reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - apply common_frame;[reflexivity|exact Before].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply unchanged_kind;[exact NonzeroActor|exact At|exact Before|reflexivity|reflexivity].
 - eapply invoked;[exact Before|reflexivity|exact Invoke|reflexivity].
 - eapply returned;[exact Before|destruct answer;reflexivity|exact Reply|intros;reflexivity].
Qed.

Theorem worker_main_thread before actor after:R.Step before actor after->actor<>0->
 P.threads(R.ref after)0=P.threads(R.ref before)0.
Proof.
 intro Run;destruct Run;intro Nonzero;try reflexivity.
 - eapply SourceTypedRefThreadFrames.invoke_other;[eassumption|congruence].
 - eapply SourceTypedRefThreadFrames.tick_other;[eassumption|congruence].
 - eapply SourceTypedRefThreadFrames.invoke_other;[eassumption|congruence].
Qed.

Lemma get_tick_event raw actor out event:A.Fits bool unit(A.Get bool unit)(P.threads raw actor)->
 P.tick actor raw=Some(out,event)->event=P.Silent \/ exists value,event=P.Read actor value.
Proof.
 intros Fit Tick;unfold P.tick in Tick.
 destruct(P.threads raw actor)as[| |f|value copied|f value|reply|replacement];cbn[A.Fits]in Fit;try contradiction;try discriminate.
 - destruct(P.cell raw);inversion Tick;left;reflexivity.
 - destruct copied;inversion Tick;[right;eexists;reflexivity|left;reflexivity].
Qed.
Lemma get_tick_good value raw actor out event:A.Fits bool unit(A.Get bool unit)(P.threads raw actor)->
 P.Good value raw->P.tick actor raw=Some(out,event)->P.Good value out.
Proof.
 intros Fit Good Tick;destruct(P.refinement bool unit value raw actor out event Good Tick)as[next[Observed After]].
 destruct(get_tick_event raw actor out event Fit Tick)as[Silent|[answer Read]];subst event;cbn[P.Observe]in Observed.
 - subst next;exact After.
 - destruct Observed as[Answer Next];subst next;exact After.
Qed.
Theorem worker_good value before actor after:R.Step before actor after->P.Good value(R.ref before)->P.Good value(R.ref after).
Proof.
 intro Run;destruct Run;intro Good;try exact Good.
 - eapply H.invoke_valid;[exact Good|eassumption].
 - eapply get_tick_good;[eassumption|exact Good|eassumption].
 - eapply H.invoke_valid;[exact Good|eassumption].
Qed.

Theorem main_invoke s raw:H.invoke bool unit 0(H.Swap true)(R.ref s)=Some raw->Workers s->
 Workers(R.common_changed s(W.stopped(R.common s)raw)).
Proof.
 intros Invoke Before observer Nonzero;eapply S.required_frame.
 - eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Nonzero].
 - exact(Before observer Nonzero).
Qed.
Theorem main_tick s raw event:P.tick 0(R.ref s)=Some(raw,event)->Workers s->
 Workers(R.common_changed s(W.stopped(R.common s)raw)).
Proof.
 intros Tick Before observer Nonzero;eapply S.required_frame.
 - eapply SourceTypedRefThreadFrames.tick_other;[exact Tick|exact Nonzero].
 - exact(Before observer Nonzero).
Qed.
Theorem swap_blocked(raw out:P.State bool unit):P.threads raw 0=P.WaitingSwap true->
 P.tick 0 raw=Some(out,P.Silent)->P.cell raw=None /\ out=raw.
Proof.
 intros Pending Tick;unfold P.tick in Tick;rewrite Pending in Tick;destruct(P.cell raw)eqn:Cell;[discriminate|].
 inversion Tick;split;reflexivity.
Qed.
Theorem swap_written(raw out:P.State bool unit)old:P.threads raw 0=P.WaitingSwap true->
 P.tick 0 raw=Some(out,P.Swapped 0 old true)->
 P.cell out=Some true /\ P.threads out 0=P.Returned(inl old).
Proof.
 intros Pending Tick;unfold P.tick in Tick;rewrite Pending in Tick;destruct(P.cell raw)eqn:Cell;[|discriminate].
 inversion Tick;subst;split;[reflexivity|cbn[P.threads];apply P.same].
Qed.
Theorem swap_good value(raw out:P.State bool unit)old:P.Good value raw->
 P.tick 0 raw=Some(out,P.Swapped 0 old true)->P.Good true out.
Proof.
 intros Good Tick;destruct(P.refinement bool unit value raw 0 out(P.Swapped 0 old true)Good Tick)as[next[Observed After]].
 cbn[P.Observe]in Observed;destruct Observed as[Old Next];subst next;exact After.
Qed.
End SourceParallelRefinedStopWorkerFrames.
Print Assumptions SourceParallelRefinedStopWorkerFrames.worker_classified.
Print Assumptions SourceParallelRefinedStopWorkerFrames.worker_good.
Print Assumptions SourceParallelRefinedStopWorkerFrames.swap_good.
