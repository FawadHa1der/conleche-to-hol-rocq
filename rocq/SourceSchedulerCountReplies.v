(** Exact boolean replies of arbitrarily interleaved source decrement
    calls. A derived token-count bound suffices for once-ready behavior,
    even when individual get/modify calls overlap. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerCountCalls
 SourceSchedulerCountHistory SourceSchedulerTokenConsumption.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCountReplies.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module K:=SourceSchedulerCountCalls.
Module C:=SourceSchedulerCountHistory.
Module T:=SourceSchedulerTokenConsumption.
Fixpoint answers(events:list(P.Event nat nat)):=match events with
 |[]=>[]|P.Modify _ _ answer _::rest=>(answer=?0)::answers rest|_::rest=>answers rest end.
Theorem observed value events out:H.Observations nat nat value events out->Forall C.AllowedEvent events->
 answers events=T.replies value(C.decrements events).
Proof.
 intro Trace;induction Trace as[value|value event mid events out Seen Rest IH];intro All;[reflexivity|].
 inversion All as[|ev tail EventOk AllRest];subst ev tail.
 destruct event as[|owner read|owner old answer next|owner old next];
 cbn[P.Observe C.AllowedEvent answers C.decrements C.decrement]in Seen,EventOk|-*.
 - subst mid;apply IH;exact AllRest.
 - destruct Seen as[Read Next];subst mid;apply IH;exact AllRest.
 - destruct Seen as[Old Next];subst old mid;unfold K.decrement in EventOk.
   injection EventOk as Answer Value;subst answer next;cbn[Nat.add T.replies];f_equal;apply IH;exact AllRest.
 - contradiction.
Qed.
Theorem initialized initial events out:C.Runs(P.initial initial)events out->
 answers events=T.replies initial(C.decrements events).
Proof.
 intro Run;destruct(C.history _ _ _ Run ltac:(intro;exact I))as[Trace[Safe All]].
 destruct(H.initialized nat nat initial events out Trace)as[value[Seen Good]].
 eapply observed;[exact Seen|exact All].
Qed.
Theorem ready_once initial events out first second:C.Runs(P.initial initial)events out->
 C.decrements events<=initial->first<C.decrements events->second<C.decrements events->
 nth_error(answers events)first=Some true->nth_error(answers events)second=Some true->first=second.
Proof.
 intros Run Bound First Second FirstRead SecondRead;rewrite(initialized initial events out Run)in FirstRead,SecondRead.
 exact(T.unique_ready initial(C.decrements events)first second Bound First Second FirstRead SecondRead).
Qed.
End SourceSchedulerCountReplies.
Print Assumptions SourceSchedulerCountReplies.initialized.
Print Assumptions SourceSchedulerCountReplies.ready_once.
