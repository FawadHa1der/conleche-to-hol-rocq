(** The full actual push call has the proved cross-array footprint. The
    slot bound is derived from its actual free-probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema
  AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushInvoke AguaLArenaWordPushProtected AguaLArenaSchemas AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushInvoke AguaLArenaWordPushProtected AguaLArenaSchemas AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordCallProtected.
Local Opaque U W.
Theorem word_call_protected p name fuel c s tier key j d values final :
  recordWidth (constructorSchema c)=W 1 ->
  U tier<2 -> TierLayout (constructorSchema c) (heap s) tier ->
  keyedProbe (slotArray (constructorSchema c)) (heap s) tier (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema c)) ->
  invoke p (exec p fuel) name [tier;key;j] s=Ok (values,final) ->
  ConstructorFrame c (heap s) (heap final).
Proof.
  intros Width Tier Layout Probe Lookup Run.
  change (storeProbe (constructorSchema c) (heap s) tier (fun _=>true) true key (fnvWord key)=[W 0;W 0;j;d]) in Probe.
  destruct (store_probe_free_slot (constructorSchema c) (heap s) tier (fun _=>true) true key (fnvWord key) j d Layout Probe) as [Slot Free].
  apply invoke_body with (fd:=completeWordPush (constructorSchema c)) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordPushBody (recordArray (constructorSchema c)) (slotArray (constructorSchema c)) (countAddress (constructorSchema c))
      (mapS (lvF 4) (growCode (slotArray (constructorSchema c)) ExactWord)))
    (State (heap s) (localsInit [tier;key;j]))=Ok (r,last)) in Body.
  pose proof (word_push_protected p fuel c (State (heap s) (localsInit [tier;key;j]))
    r last Width Tier Layout Slot Body) as Frame.
  subst final; exact Frame.
Qed.
Print Assumptions word_call_protected.
End AguaLArenaWordCallProtected.
