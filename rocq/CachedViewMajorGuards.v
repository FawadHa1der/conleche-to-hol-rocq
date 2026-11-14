(** Pointwise equality of all table-based major rescue guards. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedMajorGuards CachedViewProjection.
Unset Implicit Arguments.
Module CachedViewMajorGuards.
Import BlockInstallation.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Lemma forall_same A(f g:A->bool):
 (forall x,f x=g x)->forall xs,forallb f xs=forallb g xs.
Proof. intros Same xs;induction xs;cbn[forallb];[reflexivity|rewrite Same,IHxs;reflexivity]. Qed.
Theorem tower T nF:CachedMajorGuards.towerSlotsAllF a T nF=CachedMajorGuards.towerSlotsAllF b T nF.
Proof. unfold CachedMajorGuards.towerSlotsAllF;apply forall_same;intro j;rewrite(CachedViewProjection.project a b Table);reflexivity. Qed.
Theorem and_rescue ctor nP ust:CachedMajorGuards.andRescueSlotsF a ctor nP ust=CachedMajorGuards.andRescueSlotsF b ctor nP ust.
Proof. unfold CachedMajorGuards.andRescueSlotsF;apply forall_same;intro j;rewrite(CachedViewProjection.project a b Table);reflexivity. Qed.
End Reads.
End CachedViewMajorGuards.
Print Assumptions CachedViewMajorGuards.and_rescue.
