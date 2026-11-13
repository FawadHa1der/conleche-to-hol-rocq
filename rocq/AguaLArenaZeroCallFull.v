(** Complete zero-push calls return an actual zero-denoting handle, with
    the updated nullary store aligned to the preserved physical graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaZeroCallConstruction AguaLArenaZeroFreshDenotation AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroPushCallNames AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaZeroCallConstruction AguaLArenaZeroFreshDenotation AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroPushCallNames AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroCallFull.
Local Opaque U W.
Theorem zero_call_full_persistent N names graph p name fuel growth state j d values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) false
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 0) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup Run.
  destruct (zero_call_constructs_persistent graph p name fuel growth state j d values final Built Obs Store Probe Lookup Run)
    as [Empty [Values [Locals [Constructed [Observed Post]]]]].
  split; [exact Values|]; split; [exact Locals|].
  pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Frame:ConstructorFrame CZero (heap state) (heap final)).
  { exact (zero_call_protected p name fuel growth state (W 0) j d values final _ eq_refl Persistent Layout0 Probe Lookup Run). }
  assert (Mode:levelScratchOpen graph=false).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply zero_full_post_append; [exact Built|exact Frame|exact Stores|exact Constructed| |].
  - rewrite Mode; exact Post.
  -
  exact (zero_after_denotes N names graph (heap state) false Built Obs Empty
    ltac:(discriminate)).
Qed.
Print Assumptions zero_call_full_persistent.
Theorem zero_call_full_scratch N names graph p name fuel growth state j d values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) true
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 1) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (zero_call_constructs_scratch graph p name fuel growth state j d values final true Built Obs Store Probe Lookup Run)
    as [Empty [Values [Locals [Constructed [Observed Post]]]]].
  split; [exact Values|]; split; [exact Locals|].
  pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Frame:ConstructorFrame CZero (heap state) (heap final)).
  { exact (zero_call_protected p name fuel growth state (W 1) j d values final _ eq_refl Scratch Layout1 Probe Lookup Run). }
  assert (Mode:levelScratchOpen graph=true).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply zero_full_post_append; [exact Built|exact Frame|exact Stores|exact Constructed| |].
  - rewrite Mode; exact Post.
  -
  exact (zero_after_denotes N names graph (heap state) true Built Obs Empty
    (fun _=>Open)).
Qed.
Print Assumptions zero_call_full_scratch.
End AguaLArenaZeroCallFull.
