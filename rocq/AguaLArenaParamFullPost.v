(** Parameter results retain all five complete stores in the same constructed
    graph, rather than just the parameter table that the call updates. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash
  AguaLArenaWordAppend AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelConstruction AguaLArenaParamCallConstruction AguaLArenaLevelStores AguaLArenaParamLevelStores
  AguaLArenaProtectedObservations.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaParamCallConstruction AguaLArenaLevelStores AguaLArenaParamLevelStores AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaParamFullPost.
Definition ParamFullPost N names before named value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (TreeParam named).
Theorem param_full_post_hit N names graph named value m :
  LevelConstructed graph -> LevelStores graph m ->
  LevelDenotes N names graph value (TreeParam named) -> ParamFullPost N names graph named value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V; exact V|];
    exact (conj Built (conj Stores Value)).
Qed.
Theorem param_full_post_append N names graph named value m mf scratch key :
  LevelConstructed graph -> ConstructorFrame CParam m mf -> LevelStores graph m ->
  LevelConstructed (paramAfter graph m scratch key) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord mf (levelScratchOpen graph)
    (paramRows (persistentLevels (paramAfter graph m scratch key)))
    (paramRows (scratchLevels (paramAfter graph m scratch key))) ->
  LevelDenotes N names (paramAfter graph m scratch key) value (TreeParam named) ->
  ParamFullPost N names graph named value mf.
Proof.
  intros Before Frame Stores Built Own Value; exists (paramAfter graph m scratch key); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - split; [exact Built|]; split; [|exact Value].
    eapply param_after_level_stores; eassumption.
Qed.
Print Assumptions param_full_post_append.
End AguaLArenaParamFullPost.
