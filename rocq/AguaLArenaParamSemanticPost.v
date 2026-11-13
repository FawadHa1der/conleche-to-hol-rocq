(** Semantic parameter-level results retain the same full physical word
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaParamCallConstruction AguaLArenaParamFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaParamCallConstruction AguaLArenaParamFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamSemanticPost.
Definition ParamPost N names before name value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
  WordStore word LevelKind (constructorSchema CParam) fnvWord m (levelScratchOpen graph) (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) /\
  LevelDenotes N names graph value (TreeParam name).
Theorem param_observed_store_mode graph m on : LevelObserved graph m ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord m on (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord m (levelScratchOpen graph) (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)).
Proof.
  intros Obs Store; pose proof Store as [_ [Flag _]].
  assert (Mode:levelScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem param_post_hit N names graph name value m on :
  LevelConstructed graph -> LevelObserved graph m ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord m on (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  LevelDenotes N names graph value (TreeParam name) -> ParamPost N names graph name value m.
Proof.
  intros Built Obs Store Value; exists graph; split; [intros h n d View; exact View|];
    split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
  exact (param_observed_store_mode graph m on Obs Store).
Qed.
Theorem param_post_append N names graph name value m mf scratch key on :
  LevelConstructed graph -> LevelConstructed (paramAfter graph m scratch key) ->
  LevelObserved (paramAfter graph m scratch key) mf ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord mf on (paramRows (persistentLevels (paramAfter graph m scratch key)))
      (paramRows (scratchLevels (paramAfter graph m scratch key))) ->
  LevelDenotes N names (paramAfter graph m scratch key) value (TreeParam name) ->
  ParamPost N names graph name value mf.
Proof.
  intros Before Built Obs Store Value; exists (paramAfter graph m scratch key); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
    exact (param_observed_store_mode (paramAfter graph m scratch key) mf on Obs Store).
Qed.
Print Assumptions param_post_append.
End AguaLArenaParamSemanticPost.
