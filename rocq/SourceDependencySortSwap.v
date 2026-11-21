(** Vector.swap's finite-array value operation, used by the pinned
    qpartition implementation. It preserves the permutation even when
    the two indices coincide; out-of-range cases leave the list intact. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencySortSwap.
Section Values.
Context(A:Type).
Definition swap(xs:list A)i j:=match nth_error xs i,nth_error xs j with
 |Some x,Some y=>ExportRoundsSet.set A(ExportRoundsSet.set A xs i y)j x|_,_=>xs end.
Lemma exchange xs:forall i before after,nth_error xs i=Some before->
 Permutation(before::ExportRoundsSet.set A xs i after)(after::xs).
Proof.
 induction xs as[|x rest IH];intros[|i]before after Found;try discriminate.
 - injection Found as Equal;subst x;cbn[ExportRoundsSet.set];apply perm_swap.
 - cbn[nth_error]in Found;cbn[ExportRoundsSet.set].
   eapply perm_trans;[apply perm_swap|].
   eapply perm_trans;[apply perm_skip;apply IH;exact Found|apply perm_swap].
Qed.
Theorem permutation xs:forall i j,Permutation(swap xs i j)xs.
Proof.
 induction xs as[|x rest IH];intros i j;[unfold swap;rewrite !nth_error_nil;reflexivity|].
 destruct i as[|i],j as[|j];unfold swap;cbn[nth_error ExportRoundsSet.set].
 - reflexivity.
 - destruct(nth_error rest j)as[y|]eqn:At;[apply exchange;exact At|reflexivity].
 - destruct(nth_error rest i)as[y|]eqn:At;[apply exchange;exact At|reflexivity].
 - specialize(IH i j);unfold swap in IH;destruct(nth_error rest i), (nth_error rest j);cbn[ExportRoundsSet.set];apply perm_skip;exact IH.
Qed.
Theorem size xs i j:length(swap xs i j)=length xs.
Proof. apply Permutation_length;apply permutation. Qed.
Theorem lookup xs i j k:i<length xs->j<length xs->
 nth_error(swap xs i j)k=if k=?j then nth_error xs i else if k=?i then nth_error xs j else nth_error xs k.
Proof.
 intros I J;unfold swap.
 destruct(nth_error xs i)as[x|]eqn:AtI;[|apply nth_error_None in AtI;lia].
 destruct(nth_error xs j)as[y|]eqn:AtJ;[|apply nth_error_None in AtJ;lia].
 rewrite !ExportRoundsSet.lookup,ExportRoundsSet.size.
 assert(IB:(i<?length xs)=true)by(apply Nat.ltb_lt;exact I).
 assert(JB:(j<?length xs)=true)by(apply Nat.ltb_lt;exact J).
 rewrite IB,JB;destruct(k=?j), (k=?i);reflexivity.
Qed.
End Values.
End SourceDependencySortSwap.
Print Assumptions SourceDependencySortSwap.permutation.
