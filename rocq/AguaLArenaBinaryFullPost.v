(** Semantic binary-level results retain the same full physical packed
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation AguaLArenaLevelStores.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation AguaLArenaLevelStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryFullPost.
Definition BinaryFullPost N names imax before left right value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (binaryTree N imax left right).
Theorem binary_full_post_hit N names imax graph left right value m :
  LevelConstructed graph -> LevelStores graph m ->
  LevelDenotes N names graph value (binaryTree N imax left right) -> BinaryFullPost N names imax graph left right value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V;exact V|]; exact (conj Built (conj Stores Value)).
Qed.
Theorem binary_full_post_append N names imax graph left right value m mf scratch a b :
  LevelConstructed graph -> LevelConstructed (binaryAfter graph m imax scratch a b) ->
  LevelStores (binaryAfter graph m imax scratch a b) mf ->
  LevelDenotes N names (binaryAfter graph m imax scratch a b) value (binaryTree N imax left right) ->
  BinaryFullPost N names imax graph left right value mf.
Proof.
  intros Before Built Stores Value; exists (binaryAfter graph m imax scratch a b); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - exact (conj Built (conj Stores Value)).
Qed.
Print Assumptions binary_full_post_append.
End AguaLArenaBinaryFullPost.
