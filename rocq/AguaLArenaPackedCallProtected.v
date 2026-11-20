(** The full actual push call has the proved cross-array footprint. The
    slot bound is derived from its actual free-probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema
  AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPackedPushCode AguaLArenaPackedPushInvoke AguaLArenaPackedPushProtected AguaLArenaPackKey AguaLArenaSchemas AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPackedPushCode AguaLArenaPackedPushInvoke AguaLArenaPackedPushProtected AguaLArenaPackKey AguaLArenaSchemas AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedCallProtected.
Local Opaque U W.
Theorem packed_call_protected p name fuel c s tier a b j d values final :
  recordWidth (constructorSchema c)=W 1 ->
  U tier<2 -> TierLayout (constructorSchema c) (heap s) tier ->
  keyedProbe (slotArray (constructorSchema c)) (heap s) tier (fnvPair a b)(packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePackedPush (constructorSchema c)) ->
  invoke p (exec p fuel) name [tier;a;b;j] s=Ok (values,final) ->
  ConstructorFrame c (heap s) (heap final).
Proof.
  intros Width Tier Layout Probe Lookup Run.
  change (storeProbe (constructorSchema c) (heap s) tier (fun _=>true) true(packKey a b)(fnvPair a b)=[W 0;W 0;j;d]) in Probe.
  destruct (store_probe_free_slot (constructorSchema c) (heap s) tier (fun _=>true) true(packKey a b)(fnvPair a b) j d Layout Probe) as [Slot Free].
  apply invoke_body with (fd:=completePackedPush (constructorSchema c)) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (packedPushBody (recordArray (constructorSchema c)) (slotArray (constructorSchema c)) (countAddress (constructorSchema c))(W(nodeCapacity(constructorSchema c)))
      (mapS (lvF 5) (growCode (slotArray (constructorSchema c)) ExactPair)))
    (State (heap s) (localsInit [tier;a;b;j]))=Ok (r,last)) in Body.
  pose proof (packed_push_protected p fuel c (State (heap s) (localsInit [tier;a;b;j]))
    r last Width Tier Layout Slot Body) as Frame.
  subst final; exact Frame.
Qed.
Print Assumptions packed_call_protected.
End AguaLArenaPackedCallProtected.
