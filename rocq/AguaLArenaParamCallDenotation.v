(** Actual complete parameter push calls construct a level from its stored
    name handle and retain the aligned word store, with caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaParamLevelObservation
  AguaLArenaParamCallConstruction AguaLArenaParamFreshDenotation AguaLArenaParamSemanticPost.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction AguaLArenaParamLevelObservation
  AguaLArenaParamCallConstruction AguaLArenaParamFreshDenotation AguaLArenaParamSemanticPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamCallDenotation.
Local Opaque U W.
Theorem param_call_denotes_persistent N names graph p name fuel state key named j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  names key=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) false (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    ParamPost N names graph named (makeHandle (constructorSchema CParam) (W 0) i) (heap final).
Proof.
  intros Built Obs Name Store Probe Lookup Run.
  destruct (param_call_constructs_persistent graph p name fuel state key j d values final Built Obs Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema CParam) (heap state) (W 0));
    split; [exact Values|]; split; [exact Locals|].
  eapply param_post_append; [exact Built|exact Constructed|exact Observed|exact Post|].
  exact (param_after_denotes N names graph (heap state) false key named Built Obs Name Bound
    ltac:(discriminate)).
Qed.
Print Assumptions param_call_denotes_persistent.
Theorem param_call_denotes_scratch N names graph p name fuel state key named j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  names key=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) true (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    ParamPost N names graph named (makeHandle (constructorSchema CParam) (W 1) i) (heap final).
Proof.
  intros Built Obs Name Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (param_call_constructs_scratch graph p name fuel state key j d values final true Built Obs Store Probe Lookup Run)
    as [Values [Locals [Bound [Constructed [Observed Post]]]]].
  exists (count (constructorSchema CParam) (heap state) (W 1));
    split; [exact Values|]; split; [exact Locals|].
  eapply param_post_append; [exact Built|exact Constructed|exact Observed|exact Post|].
  exact (param_after_denotes N names graph (heap state) true key named Built Obs Name Bound
    (fun _=>Open)).
Qed.
Print Assumptions param_call_denotes_scratch.
End AguaLArenaParamCallDenotation.
