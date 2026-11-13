(** Natural stream IDs observed through the actual word-to-natural conversion.
    The relation quantifies over every word ID, as upstream TblR does, without
    truncating or identifying unrelated natural IDs outside the word domain. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontTableRelation AguaLFrontTableOverwrite.
Import ListNotations X64Words AguaL AguaLFrontTableRelation AguaLFrontTableOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatIds.
Definition wordId i := Z.to_nat (U i).
Definition bindNatId (table:nat->option word) i value j := if Nat.eqb j i then Some value else table j.
Definition FrontNatTable array counter schema m (table:nat->option word) :=
  FrontTableRelation array counter schema m (fun i=>table (wordId i)).
Local Opaque U W.
Theorem word_id_injective i j : wordId i=wordId j -> i=j.
Proof.
  intro Equal;apply U_injective;unfold wordId in Equal;apply (f_equal Z.of_nat) in Equal.
  rewrite !Z2Nat.id in Equal by exact (proj1 (U_range _));exact Equal.
Qed.
Theorem word_id_equal i j : Nat.eqb (wordId i) (wordId j)=eqb i j.
Proof.
  destruct (Nat.eqb (wordId i) (wordId j)) eqn:Nat;destruct (eqb i j) eqn:Word;try reflexivity.
  - apply Nat.eqb_eq in Nat;apply word_id_injective in Nat;subst i;rewrite X64Words.eqb_refl in Word;discriminate.
  - apply eqb_spec in Word;subst i;rewrite Nat.eqb_refl in Nat;discriminate.
Qed.
Theorem bind_nat_word table i value j :
  bindNatId table (wordId i) value (wordId j)=bindFront (fun k=>table (wordId k)) i value j.
Proof. unfold bindNatId,bindFront;rewrite word_id_equal;reflexivity. Qed.
Theorem front_table_pointwise array counter schema m table other :
  (forall i,table i=other i) -> FrontTableRelation array counter schema m table ->
  FrontTableRelation array counter schema m other.
Proof.
  intros Equal [Size Control Prefix Dense [sparse [Sparse Agreement]]];constructor;try assumption.
  - intros i Inside;rewrite <-Equal;exact (Dense i Inside).
  - exists sparse;split;[exact Sparse|intros i Outside;rewrite <-Equal;exact (Agreement i Outside)].
Qed.
Theorem front_nat_binding array counter schema m table i value :
  FrontTableRelation array counter schema m (bindFront (fun k=>table (wordId k)) i value) ->
  FrontNatTable array counter schema m (bindNatId table (wordId i) value).
Proof.
  intro Relation;eapply front_table_pointwise;[intro j;symmetry;apply bind_nat_word|exact Relation].
Qed.
Theorem word_id_unsigned i : Z.of_nat (wordId i)=U i.
Proof. unfold wordId;apply Z2Nat.id;exact (proj1 (U_range i)). Qed.
Theorem word_id_range i : Z.of_nat (wordId i)<wordModulus.
Proof. rewrite word_id_unsigned;exact (proj2 (U_range i)). Qed.
Theorem word_id_of_nat n : Z.of_nat n<wordModulus -> wordId (W (Z.of_nat n))=n.
Proof. intro Bound;unfold wordId;rewrite U_W,Z.mod_small by lia;apply Nat2Z.id. Qed.
Print Assumptions front_nat_binding.
Print Assumptions word_id_of_nat.
End AguaLFrontNatIds.
