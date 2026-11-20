(** Completed claims either publish their own computed result or were
    skipped behind a failure whose result is already published. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedPoolOne CachedPoolRawEvidence CachedPoolSchedule
 CachedPoolScheduleRows CachedPoolScheduleLimit.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleCoverage.
Import CachedPoolSchedule.
Definition Covered ts k:=(exists r,In(k,r)(CachedPoolScheduleRows.all ts)) \/
 exists j error,j<=k /\ In(j,inl error)(CachedPoolScheduleRows.all ts).
Definition Certificate n ts t:=forall k observed,In(k,observed)(claims t)->k<n->Covered ts k.
Definition Holds n s:=Forall(Certificate n(workers s))(workers s).
Lemma monotone xs ys k:(forall entry,In entry(CachedPoolScheduleRows.all xs)->In entry(CachedPoolScheduleRows.all ys))->
 Covered xs k->Covered ys k.
Proof.
 intros Extend[[r Present]|[j[e[Bound Present]]]];
 [left;exists r;apply Extend;exact Present|right;exists j,e;split;[exact Bound|apply Extend;exact Present]].
Qed.
Lemma frame n xs ys:(forall entry,In entry(CachedPoolScheduleRows.all xs)->In entry(CachedPoolScheduleRows.all ys))->
 Forall(Certificate n xs)xs->Forall(Certificate n ys)xs.
Proof.
 intros Extend Before;apply Forall_impl with(P:=Certificate n xs);[|exact Before].
 intros t Old k observed Member Inside;apply(monotone xs ys k Extend);exact(Old k observed Member Inside).
Qed.
Lemma initial_holds count n:Holds n(initial count n).
Proof.
 unfold Holds,initial;cbn[workers];induction count;constructor;[intros k observed Member;contradiction|exact IHcount].
Qed.
Theorem tick mode fe pcs s w out:CachedPoolScheduleLimit.Holds(length pcs)s->Holds(length pcs)s->
 CachedPoolSchedule.tick mode fe pcs w s=Some out->Holds(length pcs)out.
Proof.
 intros[Limit Reads]Before Run;pose proof(CachedPoolScheduleRows.tick mode fe pcs s w out Run)as Extend.
 pose proof(frame(length pcs)(workers s)(workers out)Extend Before)as Framed.
 unfold CachedPoolSchedule.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 assert(Old:Certificate(length pcs)(workers out)t).
 {apply Forall_forall with(x:=t)in Framed;[exact Framed|eapply nth_error_In;exact At]. }
 assert(ReadWitness:CachedPoolScheduleLimit.ReadSafe(length pcs)(workers s)t).
 {apply Forall_forall with(x:=t)in Reads;[exact Reads|eapply nth_error_In;exact At]. }
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;unfold Holds,update;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact Old].
 - destruct(nth_error pcs(cursor s))as[pc|]eqn:Record;inversion Run;subst out;unfold Holds;cbn[workers];apply CachedPoolRawEvidence.set_forall.
   + exact Framed.
   + exact Old.
   + exact Framed.
   + intros j l Member Inside;cbn[claims]in Member;apply in_app_iff in Member as[Prior|[Equal|Impossible]].
     * exact(Old j l Prior Inside).
     * inversion Equal;subst j l;apply nth_error_None in Record;lia.
     * contradiction.
 - inversion Run;subst out;unfold Holds,update;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact Old].
 - destruct(nth_error pcs k)as[pc|]eqn:Record;[|discriminate];inversion Run;subst out;unfold Holds;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|].
   intros j l Member Inside;cbn[claims]in Member;apply in_app_iff in Member as[Prior|[Equal|Impossible]].
   + exact(Old j l Prior Inside).
   + inversion Equal;subst j l;destruct(k<?observed)eqn:Guard.
     * left;exists(CachedPending.worker mode fe k pc);eapply CachedPoolScheduleRows.set_new;[exact At|].
       cbn[rows];unfold CachedPoolOne.raw;rewrite Guard;cbn[fst];apply in_or_app;right;left;reflexivity.
     * apply Nat.ltb_ge in Guard;cbn[CachedPoolScheduleLimit.ReadSafe phase]in ReadWitness.
       destruct ReadWitness as[Initial|[error Present]];[lia|].
       right;exists observed,error;split;[exact Guard|apply Extend;exact Present].
   + contradiction.
Qed.
Theorem runs mode fe pcs s out:CachedPoolScheduleLimit.Holds(length pcs)s->Holds(length pcs)s->
 Runs mode fe pcs s out->Holds(length pcs)out.
Proof.
 intros Limit Before Trace;induction Trace;[exact Before|].
 apply IHTrace;[exact(CachedPoolScheduleLimit.tick mode fe pcs s w mid Limit H)|exact(tick mode fe pcs s w mid Limit Before H)].
Qed.
End CachedPoolScheduleCoverage.
Print Assumptions CachedPoolScheduleCoverage.runs.
