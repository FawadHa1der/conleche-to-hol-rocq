(** Complete actual successor interning preserves physical name decoding
    despite its record, metadata, slot, count and optional growth writes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaSuccInternNames AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaSuccInternNames AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaSuccCallNames.
Theorem succ_call_names_preserved names table p fuel name findName pushName pb sb state key on persistent scratch values final :
  NameStores names (heap state) ->
  WordStore word LevelKind (constructorSchema CSucc) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    forall nf h,denoteMemoryName (heap final) nf h=denoteMemoryName (heap state) nf h.
Proof.
  intros Names Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (succ_intern_names names table p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last Names Store Find Push Body) as [value [Signal All]].
  subst final; split; [reflexivity|]; split; [exact All|]; intros nf h.
  change (denoteMemoryName (heap last) nf h=denoteMemoryName (heap state) nf h).
  rewrite (name_memory_readback names (heap state) (proj1 Names)),
    (name_memory_readback names (heap last) (proj1 All)); reflexivity.
Qed.
Print Assumptions succ_call_names_preserved.
End AguaLArenaSuccCallNames.
