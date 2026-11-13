(** Complete actual anonymous-name interning preserves all complete level stores
    despite its record, metadata, slot, count and optional growth writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaAnonInternLevels AguaLArenaLevelStores AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaAnonInternLevels AguaLArenaLevelStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaAnonCallLevels.
Local Opaque U W.
Theorem anon_call_levels_preserved names p fuel name findName pushName growth state on persistent scratch values final :
  LevelStores names (heap state) ->
  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind 34) -> lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ LevelStores names (heap final).
Proof.
  intros Names Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap state) (localsInit []))=Ok (r,last)) in Body.
  destruct (anon_intern_levels names p fuel findName pushName growth (State (heap state) (localsInit []))
    on persistent scratch r last Names Store Find Push Body) as [value [Signal All]].
  subst final; split; [reflexivity|exact All].
Qed.
Print Assumptions anon_call_levels_preserved.
End AguaLArenaAnonCallLevels.
