(** Full parameter interning calls restore every caller local and return a
    recursively denoting parameter in a physically observed constructed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaParamInternFull.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaParamInternFull.
Unset Implicit Arguments.
Module AguaLArenaParamInvokeFull.
Local Opaque U W.
Theorem param_invoke_full N names graph p fuel name findName pushName pb sb state key named on values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) -> names key=Some named ->
  WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ ParamFullPost N names graph named value (heap final).
Proof.
  intros Stores Built Obs Child Bases Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (param_intern_full N names graph p fuel findName pushName pb sb
    (State (heap state) (localsInit [key])) named on r last Stores Built Obs Child Bases Store Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.
Print Assumptions param_invoke_full.
End AguaLArenaParamInvokeFull.
