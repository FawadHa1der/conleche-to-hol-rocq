(** Zero results retain all five complete stores in the same constructed
    graph, rather than just the zero table that the call updates. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash
  AguaLArenaNullaryAppend AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelConstruction AguaLArenaZeroCallConstruction AguaLArenaLevelStores AguaLArenaZeroLevelStores
  AguaLArenaProtectedObservations.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaNullaryAppend
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaZeroCallConstruction AguaLArenaLevelStores AguaLArenaZeroLevelStores AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaZeroFullPost.
Definition ZeroFullPost N names before value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (TreeZero).
Theorem zero_full_post_hit N names graph value m :
  LevelConstructed graph -> LevelStores graph m ->
  LevelDenotes N names graph value (TreeZero) -> ZeroFullPost N names graph value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V; exact V|];
    exact (conj Built (conj Stores Value)).
Qed.
Theorem zero_full_post_append N names graph value m mf scratch :
  LevelConstructed graph -> ConstructorFrame CZero m mf -> LevelStores graph m ->
  LevelConstructed (zeroAfter graph scratch) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf (levelScratchOpen graph)
    (zeroRows (persistentLevels (zeroAfter graph scratch)))
    (zeroRows (scratchLevels (zeroAfter graph scratch))) ->
  LevelDenotes N names (zeroAfter graph scratch) value (TreeZero) ->
  ZeroFullPost N names graph value mf.
Proof.
  intros Before Frame Stores Built Own Value; exists (zeroAfter graph scratch); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - split; [exact Built|]; split; [|exact Value].
    eapply zero_after_level_stores; eassumption.
Qed.
Print Assumptions zero_full_post_append.
End AguaLArenaZeroFullPost.
