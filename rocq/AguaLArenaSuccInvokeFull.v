(** Full successor interning calls restore every caller local and return a
    recursively denoting successor in a physically observed constructed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccSemanticPost AguaLArenaLevelStores AguaLArenaSuccFullPost AguaLArenaSuccInternFull.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccSemanticPost AguaLArenaLevelStores AguaLArenaSuccFullPost AguaLArenaSuccInternFull.
Unset Implicit Arguments.
Module AguaLArenaSuccInvokeFull.
Local Opaque U W.
Theorem succ_invoke_full N names graph p fuel name findName pushName pb sb state key child on values final :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordBases (constructorSchema CSucc) pb sb ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ SuccFullPost N names graph child value (heap final).
Proof.
  intros Stores Built Obs Child Bases Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (succ_intern_full N names graph p fuel findName pushName pb sb
    (State (heap state) (localsInit [key])) child on r last Stores Built Obs Child Bases Store Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.
Print Assumptions succ_invoke_full.
End AguaLArenaSuccInvokeFull.
