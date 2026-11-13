(** Complete actual binary level interning has the frontend table footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaPairColumnPushInvoke
  AguaLArenaPairLevelInternCode AguaLFrontAllTableFrame AguaLFrontBinaryInternFrame AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaPairColumnPushInvoke
  AguaLArenaPairLevelInternCode AguaLFrontAllTableFrame AguaLFrontBinaryInternFrame AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLFrontBinaryInvokeFrame.
Local Opaque U W.
Theorem front_binary_invoke_frame imax table p fuel name findName pushName pb sb state a b on persistent scratch values final :
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ FrontTablesFrame (heap state) (heap final).
Proof.
  intros Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactPairLevelIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (pairLevelInternBody findName pushName pb sb)
    (State (heap state) (localsInit [a;b]))=Ok (r,last)) in Body.
  destruct (front_binary_intern_body_frame imax table p fuel findName pushName pb sb (State (heap state) (localsInit [a;b]))
    on persistent scratch r last Store Find Push Body) as [value [Signal All]].
  subst final;split;[reflexivity|exact All].
Qed.
Print Assumptions front_binary_invoke_frame.
End AguaLFrontBinaryInvokeFrame.
