(** Actual complete max/imax push calls construct recursively denoting binary
    levels and retain the aligned packed store, with caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation AguaLArenaBinarySemanticPost AguaLArenaBinaryFullPost AguaLArenaLevelStores AguaLArenaBinaryLevelStores AguaLArenaPairColumnCallFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation AguaLArenaBinarySemanticPost AguaLArenaBinaryFullPost AguaLArenaLevelStores AguaLArenaBinaryLevelStores AguaLArenaPairColumnCallFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryCallFull.
Local Opaque U W.
Theorem binary_call_full_persistent N names graph imax p name fuel state a b left right j d values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) false (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    BinaryFullPost N names imax graph left right (makeHandle (constructorSchema (binaryConstructor imax)) (W 0) i) (heap final).
Proof.
  intros Stores Built Obs A B Store Probe Lookup Run.
  destruct (binary_call_constructs_persistent graph imax p name fuel state a b j d values final Built Obs
    (level_denotes_view N names graph a left A) (level_denotes_view N names graph b right B) Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema (binaryConstructor imax)) (heap state) (W 0));
    split; [exact Values|]; split; [exact Locals|].
  pose proof (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state (W 0) a b j d values final (constructor_schema_wf _) ltac:(destruct imax;reflexivity)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    eq_refl (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Run) as [_ Frame].
  assert (Mode:levelScratchOpen graph=false).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
  assert (All:LevelStores (binaryAfter graph (heap state) imax false a b) (heap final)).
  { eapply (binary_after_level_stores graph (heap state) (heap final) imax false (W 0) a b j);
      [reflexivity|exact Stores|exact Frame|].
    rewrite Mode; exact Post. }
  eapply binary_full_post_append; [exact Built|exact Constructed|exact All|].
  exact (binary_after_denotes N names graph (heap state) imax false a b left right Built Obs A B Bound
    ltac:(discriminate)).
Qed.
Print Assumptions binary_call_full_persistent.
Theorem binary_call_full_scratch N names graph imax p name fuel state a b left right j d values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) true (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    BinaryFullPost N names imax graph left right (makeHandle (constructorSchema (binaryConstructor imax)) (W 1) i) (heap final).
Proof.
  intros Stores Built Obs A B Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof (proj1 Store) as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (binary_call_constructs_scratch graph imax p name fuel state a b j d values final true Built Obs
    (level_denotes_view N names graph a left A) (level_denotes_view N names graph b right B) Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema (binaryConstructor imax)) (heap state) (W 1));
    split; [exact Values|]; split; [exact Locals|].
  pose proof (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state (W 1) a b j d values final (constructor_schema_wf _) ltac:(destruct imax;reflexivity)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    eq_refl (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Run) as [_ Frame].
  assert (Mode:levelScratchOpen graph=true).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
  assert (All:LevelStores (binaryAfter graph (heap state) imax true a b) (heap final)).
  { eapply (binary_after_level_stores graph (heap state) (heap final) imax true (W 1) a b j);
      [reflexivity|exact Stores|exact Frame|].
    rewrite Mode; exact Post. }
  eapply binary_full_post_append; [exact Built|exact Constructed|exact All|].
  exact (binary_after_denotes N names graph (heap state) imax true a b left right Built Obs A B Bound
    (fun _=>Open)).
Qed.
Print Assumptions binary_call_full_scratch.
End AguaLArenaBinaryCallFull.
