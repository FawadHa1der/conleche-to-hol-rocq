(** Binary interning's actual post computes at finite recursive depth and
    agrees with the exact recursive hasParam disjunction. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction
  AguaLArenaBinaryFreshDenotation AguaLArenaBinarySemanticPost.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations
  AguaLArenaLevelConstruction AguaLArenaBinaryFreshDenotation AguaLArenaBinarySemanticPost.
Unset Implicit Arguments.
Module AguaLArenaBinaryPostEvaluation.
Theorem binary_post_evaluated N names imax before left right value m : BinaryPost N names imax before left right value m ->
  exists graph,LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
    denoteLevel N names graph (Datatypes.S (Nat.max (treeDepth N left) (treeDepth N right))) value=
      Some (binaryTree N imax left right) /\
    levelHasParam arenaTagTable m value=boolWord (treeHasParam N left || treeHasParam N right).
Proof.
  intros [graph [Views [Built [Obs [Store D]]]]]; exists graph; split; [exact Views|];
    split; [exact Built|]; split; [exact Obs|]; split.
  - apply denote_level_complete; [exact D|destruct imax; apply Nat.le_refl].
  - pose proof (constructed_level_hasparam N names graph m value (binaryTree N imax left right) Built Obs D) as Metadata.
    destruct imax; exact Metadata.
Qed.
Print Assumptions binary_post_evaluated.
End AguaLArenaBinaryPostEvaluation.
