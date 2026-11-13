(** Zero interning's actual post computes at finite recursive depth and
    agrees with the exact constant zero metadata. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction
  AguaLArenaZeroSemanticPost.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations
  AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost.
Unset Implicit Arguments.
Module AguaLArenaZeroPostEvaluation.
Theorem zero_post_evaluated N names before value m : ZeroPost N names before value m ->
  exists graph,LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
    denoteLevel N names graph 1%nat value=
      Some TreeZero /\
    levelHasParam arenaTagTable m value=W 0.
Proof.
  intros [graph [Views [Built [Obs [Store D]]]]]; exists graph; split; [exact Views|];
    split; [exact Built|]; split; [exact Obs|]; split.
  - apply denote_level_complete; [exact D|apply Nat.le_refl].
  - pose proof (constructed_level_hasparam N names graph m value TreeZero Built Obs D) as Metadata.
    exact Metadata.
Qed.
Print Assumptions zero_post_evaluated.
End AguaLArenaZeroPostEvaluation.
