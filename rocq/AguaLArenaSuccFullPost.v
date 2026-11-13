(** Successor results retain all five complete stores in the same constructed
    graph, rather than just the successor table that the call updates. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash
  AguaLArenaWordAppend AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelConstruction AguaLArenaSuccCallConstruction AguaLArenaLevelStores AguaLArenaSuccLevelStores
  AguaLArenaProtectedObservations.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaSuccCallConstruction AguaLArenaLevelStores AguaLArenaSuccLevelStores AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaSuccFullPost.
Definition SuccFullPost N names before child value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (TreeSucc child).
Theorem succ_full_post_hit N names graph child value m :
  LevelConstructed graph -> LevelStores graph m ->
  LevelDenotes N names graph value (TreeSucc child) -> SuccFullPost N names graph child value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V; exact V|];
    exact (conj Built (conj Stores Value)).
Qed.
Theorem succ_full_post_append N names graph child value m mf scratch key :
  LevelConstructed graph -> LevelConstructed (succAfter graph m scratch key) ->
  LevelStores (succAfter graph m scratch key) mf ->
  LevelDenotes N names (succAfter graph m scratch key) value (TreeSucc child) ->
  SuccFullPost N names graph child value mf.
Proof.
  intros Before Built Stores Value; exists (succAfter graph m scratch key); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - exact (conj Built (conj Stores Value)).
Qed.
Print Assumptions succ_full_post_append.
End AguaLArenaSuccFullPost.
