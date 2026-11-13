(** Anonymous-name results compute at a fixed finite depth from the same
    physically observed graph, without an assumed name decoding function. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof
  AguaLArenaAnonSemanticPost.
Import AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical
  AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaAnonSemanticPost.
Unset Implicit Arguments.
Module AguaLArenaAnonPostEvaluation.
Theorem anon_post_evaluated before value m : AnonPost before value m ->
  exists graph, NameViewsExtend before graph /\ NameObserved graph m /\
    denoteName graph 1 value=Some NameAnon.
Proof.
  intros [graph [Views [Obs [Store D]]]]; exists graph; split; [exact Views|]; split; [exact Obs|].
  apply denote_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions anon_post_evaluated.
End AguaLArenaAnonPostEvaluation.
