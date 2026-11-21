(** Reflection of the cached-size tree relates the library's left and
    right balancing implementations, preserving balance and reversing
    the exact key sequence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeMirror.
Fixpoint mirror t:=match t with Leaf=>Leaf|Inner n k l r=>Inner n k(mirror r)(mirror l)end.
Theorem size_same t:size(mirror t)=size t.
Proof. destruct t;reflexivity. Qed.
Theorem twice t:mirror(mirror t)=t.
Proof. induction t;[reflexivity|cbn[mirror];rewrite IHt1,IHt2;reflexivity]. Qed.
Theorem keys_reversed t:keys(mirror t)=rev(keys t).
Proof.
 induction t as[|n k l IHLeft r IHRight];[reflexivity|].
 cbn[mirror keys];rewrite IHLeft,IHRight,rev_app_distr;cbn[rev];rewrite<-app_assoc;reflexivity.
Qed.
Theorem balanced t:Balanced t->Balanced(mirror t).
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];[constructor|].
 cbn[mirror];apply balanced_inner;[exact IHRight|exact IHLeft| |];rewrite !size_same.
 - unfold RootBalance in *;lia.
 - lia.
Qed.
End SourceTreeMirror.
Print Assumptions SourceTreeMirror.balanced.
