(** Full original numeric-name interning calls restore every caller local
    and return a recursively denoting name in a physically observed graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNumberInternLevels AguaLArenaLevelStores.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaFindRenaming AguaLArenaWordInternModel AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNumberInternLevels AguaLArenaLevelStores.
Unset Implicit Arguments.
Module AguaLArenaNumberCallLevels.
Local Opaque U W.
Theorem number_call_levels levels graph parent p fuel name findName pushName pb sb state pre num values final :
  LevelStores levels (heap state) -> NameStores graph (heap state) -> NameDenotes graph pre parent -> WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ LevelStores levels (heap final).
Proof.
  intros Levels All Parent Bases Find Push Lookup Run.
  apply invoke_body with (fd:=exactNumberIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (numberInternBody findName pushName pb sb)
    (State (heap state) (localsInit [pre;num]))=Ok (r,last)) in Body.
  destruct (number_intern_levels levels graph parent p fuel findName pushName pb sb
    (State (heap state) (localsInit [pre;num])) (nameScratchOpen graph) r last Levels All Parent Bases eq_refl Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.
Print Assumptions number_call_levels.
End AguaLArenaNumberCallLevels.
