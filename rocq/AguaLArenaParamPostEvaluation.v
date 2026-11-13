(** Parameter interning's actual post computes at finite recursive depth and
    agrees with the exact constant parameter metadata. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction
  AguaLArenaParamSemanticPost.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations
  AguaLArenaLevelConstruction AguaLArenaParamSemanticPost.
Unset Implicit Arguments.
Module AguaLArenaParamPostEvaluation.
Theorem param_post_evaluated N names before name value m : ParamPost N names before name value m ->
  exists graph,LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
    denoteLevel N names graph 1%nat value=
      Some (TreeParam name) /\
    levelHasParam arenaTagTable m value=W 1.
Proof.
  intros [graph [Views [Built [Obs [Store D]]]]]; exists graph; split; [exact Views|];
    split; [exact Built|]; split; [exact Obs|]; split.
  - apply denote_level_complete; [exact D|apply Nat.le_refl].
  - pose proof (constructed_level_hasparam N names graph m value (TreeParam name) Built Obs D) as Metadata.
    exact Metadata.
Qed.
Print Assumptions param_post_evaluated.
End AguaLArenaParamPostEvaluation.
