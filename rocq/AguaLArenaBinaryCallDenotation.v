(** Actual complete max/imax push calls construct recursively denoting binary
    levels and retain the aligned packed store, with caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation AguaLArenaBinarySemanticPost.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation AguaLArenaBinarySemanticPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryCallDenotation.
Local Opaque U W.
Theorem binary_call_denotes_persistent N names graph imax p name fuel state a b left right j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) false (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    BinaryPost N names imax graph left right (makeHandle (constructorSchema (binaryConstructor imax)) (W 0) i) (heap final).
Proof.
  intros Built Obs A B Store Probe Lookup Run.
  destruct (binary_call_constructs_persistent graph imax p name fuel state a b j d values final Built Obs
    (level_denotes_view N names graph a left A) (level_denotes_view N names graph b right B) Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema (binaryConstructor imax)) (heap state) (W 0));
    split; [exact Values|]; split; [exact Locals|].
  eapply binary_post_append; [exact Built|exact Constructed|exact Observed|exact Post|].
  exact (binary_after_denotes N names graph (heap state) imax false a b left right Built Obs A B Bound
    ltac:(discriminate)).
Qed.
Print Assumptions binary_call_denotes_persistent.
Theorem binary_call_denotes_scratch N names graph imax p name fuel state a b left right j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) true (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    BinaryPost N names imax graph left right (makeHandle (constructorSchema (binaryConstructor imax)) (W 1) i) (heap final).
Proof.
  intros Built Obs A B Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof (proj1 Store) as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (binary_call_constructs_scratch graph imax p name fuel state a b j d values final true Built Obs
    (level_denotes_view N names graph a left A) (level_denotes_view N names graph b right B) Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema (binaryConstructor imax)) (heap state) (W 1));
    split; [exact Values|]; split; [exact Locals|].
  eapply binary_post_append; [exact Built|exact Constructed|exact Observed|exact Post|].
  exact (binary_after_denotes N names graph (heap state) imax true a b left right Built Obs A B Bound
    (fun _=>Open)).
Qed.
Print Assumptions binary_call_denotes_scratch.
End AguaLArenaBinaryCallDenotation.
