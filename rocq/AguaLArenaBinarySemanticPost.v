(** Semantic binary-level results retain the same full physical packed
    store as their recursively interpreted graph and preserve all old views. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphAppend
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphAppend AguaLArenaLevelMetadataPreservation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinarySemanticPost.
Definition BinaryPost N names imax before left right value m := exists graph,
  LevelViewsExtend before graph /\ LevelConstructed graph /\ LevelObserved graph m /\
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair m (levelScratchOpen graph) (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) /\
  LevelDenotes N names graph value (binaryTree N imax left right).
Theorem binary_observed_store_mode graph imax m on : LevelObserved graph m ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair m on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair m (levelScratchOpen graph) (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax).
Proof.
  intros Obs Store; pose proof (proj1 Store) as [_ [Flag _]].
  assert (Mode:levelScratchOpen graph=on) by (rewrite <-(proj1 Obs); exact Flag).
  rewrite Mode; exact Store.
Qed.
Theorem binary_post_hit N names imax graph left right value m on :
  LevelConstructed graph -> LevelObserved graph m ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair m on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  LevelDenotes N names graph value (binaryTree N imax left right) -> BinaryPost N names imax graph left right value m.
Proof.
  intros Built Obs Store Value; exists graph; split; [intros h n d View; exact View|];
    split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
  exact (binary_observed_store_mode graph imax m on Obs Store).
Qed.
Theorem binary_post_append N names imax graph left right value m mf scratch a b on :
  LevelConstructed graph -> LevelConstructed (binaryAfter graph m imax scratch a b) ->
  LevelObserved (binaryAfter graph m imax scratch a b) mf ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair mf on (binaryRows (persistentLevels (binaryAfter graph m imax scratch a b)) imax)
      (binaryRows (scratchLevels (binaryAfter graph m imax scratch a b)) imax) ->
  LevelDenotes N names (binaryAfter graph m imax scratch a b) value (binaryTree N imax left right) ->
  BinaryPost N names imax graph left right value mf.
Proof.
  intros Before Built Obs Store Value; exists (binaryAfter graph m imax scratch a b); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 (constructed_level_invariant graph Before)).
  - split; [exact Built|]; split; [exact Obs|]; split; [|exact Value].
    exact (binary_observed_store_mode (binaryAfter graph m imax scratch a b) imax mf on Obs Store).
Qed.
Print Assumptions binary_post_append.
End AguaLArenaBinarySemanticPost.
