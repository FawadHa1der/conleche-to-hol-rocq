(** Every row produced by an actual phase-B worker records exactly the
    check at that row's index, including failing results. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax CachedPending CachedPoolOne CachedPoolWorker CachedPoolExecution.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolRowOrigins.
Definition Origin mode fe pcs k r:=exists pc,nth_error pcs k=Some pc /\ r=CachedPending.worker mode fe k pc.
Definition Rows mode fe pcs rows:=Forall(fun x:nat*CachedPending.Result nat=>Origin mode fe pcs(fst x)(snd x))rows.
Lemma one mode fe pcs k pc limit rows:nth_error pcs k=Some pc->Rows mode fe pcs rows->
 Rows mode fe pcs(fst(CachedPoolOne.raw mode fe k pc limit rows)).
Proof.
 intros At Before;unfold CachedPoolOne.raw;destruct(k<?limit);[|exact Before].
 cbn[fst];apply Forall_app;split;[exact Before|constructor;[exists pc;auto|constructor]].
Qed.
Theorem worker mode fe pcs fuel:forall claims rows out,Rows mode fe pcs rows->
 CachedPoolWorker.run mode fe pcs fuel claims rows=Some out->Rows mode fe pcs out.
Proof.
 induction fuel;intros claims rows out Before Run;cbn[CachedPoolWorker.run]in Run.
 - inversion Run;subst;exact Before.
 - destruct claims as[|[k limit]claims];[discriminate|].
   destruct(nth_error pcs k)as[pc|]eqn:At.
   + apply IHfuel with(claims:=claims)(rows:=fst(CachedPoolOne.raw mode fe k pc limit rows));[eapply one;[exact At|exact Before]|exact Run].
   + inversion Run;subst;exact Before.
Qed.
Theorem gather mode fe pcs streams:forall acc out,Forall(Rows mode fe pcs)acc->
 CachedPoolExecution.gather mode fe pcs streams acc=Some out->Forall(Rows mode fe pcs)out.
Proof.
 induction streams as[|claims streams IH];intros acc out Before Run;cbn[CachedPoolExecution.gather]in Run.
 - inversion Run;subst;exact Before.
 - destruct(CachedPoolWorker.run mode fe pcs(S(length pcs))claims[])as[rows|]eqn:Worker;[|discriminate].
   apply IH with(acc:=rows::acc);[constructor;[eapply worker;[constructor|exact Worker]|exact Before]|exact Run].
Qed.
End CachedPoolRowOrigins.
Print Assumptions CachedPoolRowOrigins.gather.
