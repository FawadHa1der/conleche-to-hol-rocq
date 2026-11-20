(** Every shared failure limit and every captured limit read is either
    the initial record count or names an actual published error row. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedPoolOne CachedPoolRawEvidence
 CachedPoolSchedule CachedPoolScheduleRows.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleLimit.
Import CachedPoolSchedule.
Definition Witness n ts l:=l=n \/ exists error,In(l,inl error)(CachedPoolScheduleRows.all ts).
Definition ReadSafe n ts t:=match phase t with Read _ l=>Witness n ts l|_=>True end.
Definition Holds n s:=Witness n(workers s)(limit s) /\ Forall(ReadSafe n(workers s))(workers s).
Lemma monotone n xs ys l:(forall entry,In entry(CachedPoolScheduleRows.all xs)->In entry(CachedPoolScheduleRows.all ys))->
 Witness n xs l->Witness n ys l.
Proof. intros Extend[Initial|[e Member]];[left;exact Initial|right;exists e;apply Extend;exact Member]. Qed.
Lemma frame n xs ys:(forall entry,In entry(CachedPoolScheduleRows.all xs)->In entry(CachedPoolScheduleRows.all ys))->
 Forall(ReadSafe n xs)xs->Forall(ReadSafe n ys)xs.
Proof.
 intros Extend All;apply Forall_impl with(P:=ReadSafe n xs);[|exact All].
 intros t Safe;unfold ReadSafe in *;destruct(phase t);try exact I;eapply monotone;eauto.
Qed.
Lemma initial_holds count n:Holds n(initial count n).
Proof.
 split;[left;reflexivity|unfold initial;cbn[workers];induction count;constructor;[exact I|exact IHcount]].
Qed.
Lemma bad_error(r:CachedPending.Result nat):CachedPoolOne.bad nat r=true->exists error,r=inl error.
Proof. destruct r as[error|k];[intro;exists error;reflexivity|discriminate]. Qed.
Theorem tick mode fe pcs s w out:Holds(length pcs)s->CachedPoolSchedule.tick mode fe pcs w s=Some out->Holds(length pcs)out.
Proof.
 intros[Limit Reads]Run;pose proof(CachedPoolScheduleRows.tick mode fe pcs s w out Run)as Extend.
 pose proof(frame(length pcs)(workers s)(workers out)Extend Reads)as Framed.
 pose proof(monotone(length pcs)(workers s)(workers out)(limit s)Extend Limit)as Prior.
 unfold CachedPoolSchedule.tick in Run;destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - inversion Run;subst out;split;[exact Prior|unfold update;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact I]].
 - destruct(nth_error pcs(cursor s));inversion Run;subst out;split;
   [exact Prior|cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact I]|
    exact Prior|cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact I]].
 - inversion Run;subst out;split;[exact Prior|unfold update;cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact Prior]].
 - destruct(nth_error pcs k)as[pc|]eqn:Record;[|discriminate];inversion Run;subst out.
   split;[|cbn[workers];apply CachedPoolRawEvidence.set_forall;[exact Framed|exact I]].
   cbn[limit];destruct((k<?observed)&&CachedPoolOne.bad nat(CachedPending.worker mode fe k pc))eqn:Lower;[|exact Prior].
   apply andb_true_iff in Lower as[Inside Bad].
   destruct(Nat.le_ge_cases(limit s)k)as[Old|New].
   + rewrite Nat.min_l by exact Old;exact Prior.
   + rewrite Nat.min_r by exact New;right.
     destruct(bad_error(CachedPending.worker mode fe k pc)Bad)as[error Result].
     exists error;cbn[workers];eapply CachedPoolScheduleRows.set_new;[exact At|].
     cbn[rows];unfold CachedPoolOne.raw;rewrite Inside,Result;cbn[fst].
     apply in_or_app;right;left;reflexivity.
Qed.
Theorem runs mode fe pcs s out:Holds(length pcs)s->Runs mode fe pcs s out->Holds(length pcs)out.
Proof.
 intros Before Trace;induction Trace;[exact Before|apply IHTrace;exact(tick mode fe pcs s w mid Before H)].
Qed.
End CachedPoolScheduleLimit.
Print Assumptions CachedPoolScheduleLimit.runs.
