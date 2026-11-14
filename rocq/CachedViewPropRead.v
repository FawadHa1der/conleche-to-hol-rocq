(** Exact proposition readers at equal constant/table views, through
    identity unwrapping, Pi peeling, binders and projection-table gates. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex PropRead CachedPropRead.
Unset Implicit Arguments.
Module CachedViewPropRead.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem unwrap fuel:forall e,CachedPropRead.unwrapIdDefs a fuel e=CachedPropRead.unwrapIdDefs b fuel e.
Proof.
 induction fuel as[|fuel IH];intro e;[reflexivity|].
 cbn[CachedPropRead.unwrapIdDefs];destruct(getAppFn e);try reflexivity;rewrite Read.
 destruct(SourceIndex.find b n)as[ci|];[destruct ci|];try reflexivity.
 destruct(PropRead.lamProj 0 value)as[[k j]|];[|reflexivity].
 match goal with |-(if ?c then _ else _)=(if ?c then _ else _)=>destruct c end;[apply IH|reflexivity].
Qed.
Theorem peel k:forall e,CachedPropRead.peelPisW a k e=CachedPropRead.peelPisW b k e.
Proof.
 induction k as[|k IH];intro e;[cbn[CachedPropRead.peelPisW];rewrite unwrap;reflexivity|].
 destruct e;cbn[CachedPropRead.peelPisW];try apply IH;rewrite unwrap;
 match goal with |-match ?w with _=>_ end= _=>destruct w end;try reflexivity;apply IH.
Qed.
Theorem head_type root d e n:CachedPropRead.headTypePW a root d e n=CachedPropRead.headTypePW b root d e n.
Proof.
 unfold CachedPropRead.headTypePW;destruct e;try reflexivity.
 - destruct(Nat.ltb n0 d);[|reflexivity];destruct(PropRead.binderDom(d-1-n0)root);[rewrite peel|];reflexivity.
 - rewrite peel;reflexivity.
 - rewrite Read;destruct(SourceIndex.find b n0);[rewrite peel|];reflexivity.
Qed.
Theorem type_go e:forall root d,CachedPropRead.typeSortPWGo a root e d=CachedPropRead.typeSortPWGo b root e d.
Proof. induction e;intros root d;cbn[CachedPropRead.typeSortPWGo];try reflexivity;try apply IHe2;apply head_type. Qed.
Theorem type_sort e:CachedPropRead.typeSortPW a e=CachedPropRead.typeSortPW b e.
Proof. apply type_go. Qed.
Theorem head_proof e:CachedPropRead.headProofPW a e=CachedPropRead.headProofPW b e.
Proof.
 unfold CachedPropRead.headProofPW;destruct e;try reflexivity.
 - apply type_sort.
 - rewrite Read;destruct(SourceIndex.find b n);[rewrite type_sort|];reflexivity.
 - rewrite Table;destruct(SourceIndex.findTable b n);[rewrite type_sort|];reflexivity.
Qed.
Theorem proof e:CachedPropRead.proofPW a e=CachedPropRead.proofPW b e.
Proof. induction e;cbn[CachedPropRead.proofPW];try assumption;apply head_proof. Qed.
Theorem negative e:CachedPropRead.notProofFast a e=CachedPropRead.notProofFast b e.
Proof. unfold CachedPropRead.notProofFast;rewrite proof;reflexivity. Qed.
Theorem positive e:CachedPropRead.isProofFast a e=CachedPropRead.isProofFast b e.
Proof. unfold CachedPropRead.isProofFast;rewrite proof;reflexivity. Qed.
End Reads.
End CachedViewPropRead.
Print Assumptions CachedViewPropRead.negative.
Print Assumptions CachedViewPropRead.positive.
