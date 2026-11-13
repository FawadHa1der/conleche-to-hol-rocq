(** Semantic zero-level results retain the same full physical nullary
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNullaryAppend AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaZeroCallConstruction AguaLArenaZeroFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaZeroCallConstruction AguaLArenaZeroFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroSemanticPost.
Definition ZeroPost N names before value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
  NullaryStore unit word LevelKind (constructorSchema CZero) m (levelScratchOpen graph) (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) /\
  LevelDenotes N names graph value TreeZero.
Theorem zero_observed_store_mode graph m on : LevelObserved graph m ->
  NullaryStore unit word LevelKind (constructorSchema CZero) m on (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) m (levelScratchOpen graph) (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)).
Proof.
  intros Obs Store; pose proof Store as [_ [Flag _]].
  assert (Mode:levelScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem zero_post_hit N names graph value m on :
  LevelConstructed graph -> LevelObserved graph m ->
  NullaryStore unit word LevelKind (constructorSchema CZero) m on (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  LevelDenotes N names graph value TreeZero -> ZeroPost N names graph value m.
Proof.
  intros Built Obs Store Value; exists graph; split; [intros h n d View; exact View|];
    split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
  exact (zero_observed_store_mode graph m on Obs Store).
Qed.
Theorem zero_post_append N names graph value mf scratch on :
  LevelConstructed graph -> LevelConstructed (zeroAfter graph scratch) ->
  LevelObserved (zeroAfter graph scratch) mf ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf on (zeroRows (persistentLevels (zeroAfter graph scratch)))
      (zeroRows (scratchLevels (zeroAfter graph scratch))) ->
  LevelDenotes N names (zeroAfter graph scratch) value TreeZero ->
  ZeroPost N names graph value mf.
Proof.
  intros Before Built Obs Store Value; exists (zeroAfter graph scratch); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
    exact (zero_observed_store_mode (zeroAfter graph scratch) mf on Obs Store).
Qed.
Print Assumptions zero_post_append.
End AguaLArenaZeroSemanticPost.
