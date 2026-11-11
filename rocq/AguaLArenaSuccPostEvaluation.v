(** Actual interning's semantic post gives a total finite evaluation at the
    constructed tree depth and the exact recursive metadata bit. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations
  AguaLArenaLevelConstruction AguaLArenaSuccSemanticPost.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph
  AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaSuccSemanticPost.
Unset Implicit Arguments.
Module AguaLArenaSuccPostEvaluation.
Theorem succ_post_evaluated N names before child value m : SuccPost N names before child value m ->
  exists graph,LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
    denoteLevel N names graph (Datatypes.S (treeDepth N child)) value=Some (TreeSucc child) /\
    levelHasParam arenaTagTable m value=boolWord (treeHasParam N child).
Proof.
  intros [graph [Views [Built [Obs [Store D]]]]]; exists graph; split; [exact Views|];
    split; [exact Built|]; split; [exact Obs|]; split.
  - apply denote_level_complete; [exact D|apply Nat.le_refl].
  - exact (constructed_level_hasparam N names graph m value (TreeSucc child) Built Obs D).
Qed.
Print Assumptions succ_post_evaluated.
End AguaLArenaSuccPostEvaluation.
