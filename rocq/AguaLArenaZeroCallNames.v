(** Complete actual zero interning preserves physical name decoding
    despite its record, metadata, slot, count and optional growth writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaZeroInternNames AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaZeroInternNames AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaZeroCallNames.
Local Opaque U W.
Theorem zero_call_names_preserved names p fuel name findName pushName growth state on persistent scratch values final :
  NameStores names (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind 9) -> lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    forall nf h,denoteMemoryName (heap final) nf h=denoteMemoryName (heap state) nf h.
Proof.
  intros Names Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap state) (localsInit []))=Ok (r,last)) in Body.
  destruct (zero_intern_names names p fuel findName pushName growth (State (heap state) (localsInit []))
    on persistent scratch r last Names Store Find Push Body) as [value [Signal All]].
  subst final; split; [reflexivity|]; split; [exact All|]; intros nf h.
  change (denoteMemoryName (heap last) nf h=denoteMemoryName (heap state) nf h).
  rewrite (name_memory_readback names (heap state) (proj1 Names)),
    (name_memory_readback names (heap last) (proj1 All)); reflexivity.
Qed.
Print Assumptions zero_call_names_preserved.
End AguaLArenaZeroCallNames.
