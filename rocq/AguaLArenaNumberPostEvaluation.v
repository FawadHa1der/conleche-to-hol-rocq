(** Numeric-name results compute at one more than the prefix depth from
    the same physically observed graph, without an assumed decoder. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNumberSemanticPost.
Import X64Words AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNumberSemanticPost.
Unset Implicit Arguments.
Module AguaLArenaNumberPostEvaluation.
Theorem number_post_evaluated before parent num value m : NumberPost before parent num value m ->
  exists graph, NameViewsExtend before graph /\ NameObserved graph m /\
    denoteName graph (Datatypes.S (nameDepth parent)) value=Some (NameNum parent (Z.to_nat (U num))).
Proof.
  intros [graph [Views [Obs [Store D]]]]; exists graph; split; [exact Views|]; split; [exact Obs|].
  apply denote_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions number_post_evaluated.
End AguaLArenaNumberPostEvaluation.
