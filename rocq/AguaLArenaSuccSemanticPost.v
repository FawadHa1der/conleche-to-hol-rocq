(** A semantic successor result retains the concrete constructed graph,
    its physical observation, and every successful pre-existing level view. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnWordRelation X64Words AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaSuccCallConstruction.
Import AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnWordRelation X64Words AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelConstruction AguaLArenaSuccCallConstruction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccSemanticPost.
Definition SuccPost N names before child value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord m (levelScratchOpen graph)
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) /\
  LevelDenotes N names graph value (TreeSucc child).
Theorem succ_observed_store_mode graph m on : LevelObserved graph m ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord m on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord m (levelScratchOpen graph)
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)).
Proof.
  intros Obs Store; pose proof (proj1 Store) as [_ [Flag _]].
  assert (Mode:levelScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem succ_post_hit N names graph child value m on :
  LevelConstructed graph -> LevelObserved graph m ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord m on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  LevelDenotes N names graph value (TreeSucc child) -> SuccPost N names graph child value m.
Proof.
  intros Built Obs Store Value; exists graph; split; [intros h n d View; exact View|];
    split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
  exact (succ_observed_store_mode graph m on Obs Store).
Qed.
Theorem succ_post_append N names graph child value m mf scratch key on :
  LevelConstructed graph -> LevelConstructed (succAfter graph m scratch key) ->
  LevelObserved (succAfter graph m scratch key) mf ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord mf on
    (succRows (persistentLevels (succAfter graph m scratch key)))
    (succRows (scratchLevels (succAfter graph m scratch key))) ->
  LevelDenotes N names (succAfter graph m scratch key) value (TreeSucc child) ->
  SuccPost N names graph child value mf.
Proof.
  intros Before Built Obs Store Value; exists (succAfter graph m scratch key); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
    exact (succ_observed_store_mode (succAfter graph m scratch key) mf on Obs Store).
Qed.
Print Assumptions succ_post_append.
End AguaLArenaSuccSemanticPost.
