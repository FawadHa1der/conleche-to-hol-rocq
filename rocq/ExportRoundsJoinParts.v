(** Exact source array fold concatenation and its indexed owner view. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsPagePartition ExportRoundsPageSlices.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsJoinParts.
Definition join A B(f:A->list B)(xs:list A):=fold_left(fun acc x=>acc++f x)xs[].
Lemma fold A B(f:A->list B)xs:forall acc,fold_left(fun acc x=>acc++f x)xs acc=acc++concat(map f xs).
Proof.
 induction xs as[|x xs IH];intro acc;cbn[fold_left map concat];[rewrite app_nil_r;reflexivity|rewrite IH,app_assoc;reflexivity].
Qed.
Theorem contents A B f xs:join A B f xs=concat(map f xs).
Proof. unfold join;rewrite fold;reflexivity. Qed.
Theorem indexed A B(f:A->list B)(g:nat->list B)xs:
 (forall i x,nth_error xs i=Some x->f x=g i)->join A B f xs=ExportRoundsPagePartition.join B g(length xs).
Proof.
 intro Point;rewrite contents,ExportRoundsPagePartition.join_contents;f_equal;apply nth_error_ext;intro i;rewrite !nth_error_map.
 destruct(nth_error xs i)as[x|]eqn:Found.
 - assert(Inside:i<length xs)by(apply nth_error_Some;rewrite Found;discriminate).
   rewrite(ExportRoundsPageSlices.seq_error(length xs)0 i Inside);cbn[option_map];f_equal;apply Point;exact Found.
 - apply nth_error_None in Found.
   assert(Absent:nth_error(seq 0(length xs))i=None)by(apply nth_error_None;rewrite length_seq;exact Found).
   rewrite Absent;reflexivity.
Qed.
End ExportRoundsJoinParts.
Print Assumptions ExportRoundsJoinParts.indexed.
