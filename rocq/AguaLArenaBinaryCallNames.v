(** Complete actual successor interning preserves physical name decoding
    despite its record, metadata, slot, count and optional growth writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaPairColumnPushInvoke
  AguaLArenaPairLevelInternCode AguaLArenaBinaryInternNames AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaPairColumnPushInvoke
  AguaLArenaPairLevelInternCode AguaLArenaBinaryInternNames AguaLArenaNameStores AguaLArenaNameMemoryReadback.
Unset Implicit Arguments.
Module AguaLArenaBinaryCallNames.
Local Opaque U W.
Theorem binary_call_names_preserved names imax table p fuel name findName pushName pb sb state a b on persistent scratch values final :
  NameStores names (heap state) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    forall nf h,denoteMemoryName (heap final) nf h=denoteMemoryName (heap state) nf h.
Proof.
  intros Names Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactPairLevelIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (pairLevelInternBody findName pushName pb sb)
    (State (heap state) (localsInit [a;b]))=Ok (r,last)) in Body.
  destruct (binary_intern_body_names names imax table p fuel findName pushName pb sb (State (heap state) (localsInit [a;b]))
    on persistent scratch r last Names Store Find Push Body) as [value [Signal All]].
  subst final; split; [reflexivity|]; split; [exact All|]; intros nf h.
  change (denoteMemoryName (heap last) nf h=denoteMemoryName (heap state) nf h).
  rewrite (name_memory_readback names (heap state) (proj1 Names)),
    (name_memory_readback names (heap last) (proj1 All)); reflexivity.
Qed.
Print Assumptions binary_call_names_preserved.
End AguaLArenaBinaryCallNames.
