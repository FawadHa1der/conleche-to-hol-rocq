(** Arbitrarily overlapping cursor calls refine to disjoint source blocks
    at their real modifyGet release points. The computed clamp and
    callback, including repeated empty claims after saturation, determine
    the complete covered prefix without an external partition premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefRestrictedHistory SourceSchedulerCursorCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorHistory.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceTypedRefRestrictedHistory.
Module C:=SourceSchedulerCursorCalls.
Fixpoint records(events:list(P.Event nat nat)):=match events with
 |[]=>[]|P.Modify _ _ answer next::rest=>seq answer(next-answer)++records rest|_::rest=>records rest end.
Theorem observed n start events finish:H.Observations nat nat start events finish->
 Forall(R.AllowedEvent(C.claim n))events->start<=n->
 start<=finish /\ finish<=n /\ records events=seq start(finish-start).
Proof.
 intro Trace;induction Trace as[v|v event mid events out Seen Rest IH];intros All Bound.
 - cbn[records];rewrite Nat.sub_diag;repeat split;assumption||lia.
 - inversion All as[|ev tail EventOk AllRest];subst ev tail.
   destruct event as[|w read|w old answer next|w old next];cbn[P.Observe R.AllowedEvent records]in Seen,EventOk|-*.
   + subst mid;apply IH;assumption.
   + destruct Seen as[Read Next];subst mid;apply IH;assumption.
   + destruct Seen as[Old Next];subst old mid;unfold C.claim in EventOk;injection EventOk as Reply Value;subst answer next.
     destruct(C.bounds n v Bound)as[Advance Limit].
     destruct(IH AllRest Limit)as[After[End Sequence]];split;[lia|split;[exact End|]].
     rewrite Sequence;replace(out-v)with((C.next n v-v)+(out-C.next n v))by lia.
     rewrite seq_app;replace(v+(C.next n v-v))with(C.next n v)by lia;reflexivity.
   + contradiction.
Qed.
Theorem initialized n events out:R.Runs(C.claim n)(P.initial 0)events out->exists cursor,
 P.Good cursor out /\ cursor<=n /\ records events=seq 0 cursor /\ NoDup(records events).
Proof.
 intro Run;destruct(R.initialized(C.claim n)0 events out Run)as[cursor[Seen[Good[Safe All]]]].
 destruct(observed n 0 events cursor Seen All(Nat.le_0_l n))as[Lower[Upper Sequence]].
 rewrite Nat.sub_0_r in Sequence;exists cursor;split;[exact Good|split;[exact Upper|split;[exact Sequence|rewrite Sequence;apply seq_NoDup]]].
Qed.
End SourceSchedulerCursorHistory.
Print Assumptions SourceSchedulerCursorHistory.initialized.
