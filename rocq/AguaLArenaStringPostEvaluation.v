(** String-name results compute at one more than the prefix depth from
    the same physically observed graph, without an assumed decoder. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaStringSemanticPost.
Import X64Words AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaStringSemanticPost.
Unset Implicit Arguments.
Module AguaLArenaStringPostEvaluation.
Theorem string_post_evaluated before parent component value m : StringPost before parent component value m ->
  exists graph, NameViewsExtend before graph /\ NameObserved graph m /\
    denoteName graph (Datatypes.S (nameDepth parent)) value=Some (NameStr parent component).
Proof.
  intros [graph [Views [Obs [Store D]]]]; exists graph; split; [exact Views|]; split; [exact Obs|].
  apply denote_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions string_post_evaluated.
End AguaLArenaStringPostEvaluation.
