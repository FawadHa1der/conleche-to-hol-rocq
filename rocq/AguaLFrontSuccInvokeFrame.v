(** Complete actual successor interning has the frontend table footprint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLFrontAllTableFrame AguaLFrontSuccInternFrame AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLFrontAllTableFrame AguaLFrontSuccInternFrame AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLFrontSuccInvokeFrame.
Theorem front_succ_invoke_frame table p fuel name findName pushName pb sb state key on persistent scratch values final :
  WordStore word LevelKind (constructorSchema CSucc) fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ FrontTablesFrame (heap state) (heap final).
Proof.
  intros Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (front_succ_intern_frame table p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last Store Find Push Body) as [value [Signal All]].
  subst final;split;[reflexivity|exact All].
Qed.
Print Assumptions front_succ_invoke_frame.
End AguaLFrontSuccInvokeFrame.
