(** Actual complete parameter push calls construct a level from its stored
    name handle and retain the aligned word store, with caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaParamLevelObservation
  AguaLArenaParamCallConstruction AguaLArenaParamFreshDenotation AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaWordCallProtected AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaParamLevelObservation
  AguaLArenaParamCallConstruction AguaLArenaParamFreshDenotation AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaWordCallProtected AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamCallFull.
Local Opaque U W.
Theorem param_call_full_persistent N names graph p name fuel state key named j d values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  names key=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) false (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    ParamFullPost N names graph named (makeHandle (constructorSchema CParam) (W 0) i) (heap final).
Proof.
  intros Stores Built Obs Name Store Probe Lookup Run.
  destruct (param_call_constructs_persistent graph p name fuel state key j d values final Built Obs Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema CParam) (heap state) (W 0));
    split; [exact Values|]; split; [exact Locals|].
  assert (Frame:ConstructorFrame CParam (heap state) (heap final)).
  { eapply (word_call_protected p name fuel CParam state (W 0) key j d values final); [reflexivity|reflexivity| |exact Probe|exact Lookup|exact Run].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 Store))))). }
  assert (Mode:levelScratchOpen graph=false).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply param_full_post_append; [exact Built|exact Frame|exact Stores|exact Constructed| |].
  - rewrite Mode; exact Post.
  -
  exact (param_after_denotes N names graph (heap state) false key named Built Obs Name Bound
    ltac:(discriminate)).
Qed.
Print Assumptions param_call_full_persistent.
Theorem param_call_full_scratch N names graph p name fuel state key named j d values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  names key=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) true (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    ParamFullPost N names graph named (makeHandle (constructorSchema CParam) (W 1) i) (heap final).
Proof.
  intros Stores Built Obs Name Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (param_call_constructs_scratch graph p name fuel state key j d values final true Built Obs Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema CParam) (heap state) (W 1));
    split; [exact Values|]; split; [exact Locals|].
  assert (Frame:ConstructorFrame CParam (heap state) (heap final)).
  { eapply (word_call_protected p name fuel CParam state (W 1) key j d values final); [reflexivity|reflexivity| |exact Probe|exact Lookup|exact Run].
    exact (proj2 (proj2 (proj2 (proj2 (proj2 Store))))). }
  assert (Mode:levelScratchOpen graph=true).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply param_full_post_append; [exact Built|exact Frame|exact Stores|exact Constructed| |].
  - rewrite Mode; exact Post.
  -
  exact (param_after_denotes N names graph (heap state) true key named Built Obs Name Bound
    (fun _=>Open)).
Qed.
Print Assumptions param_call_full_scratch.
End AguaLArenaParamCallFull.
