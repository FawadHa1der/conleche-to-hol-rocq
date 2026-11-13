(** The full actual push call has the proved cross-array footprint. The
    slot bound is derived from its actual free-probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema
  AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushInvoke AguaLArenaWordPushFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushInvoke AguaLArenaWordPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordCallFrame.
Local Opaque U W.
Theorem word_call_frame p name fuel schema s tier key j d values final :
  SchemaWF schema -> recordWidth schema=W 1 ->
  U tier<2 -> TierLayout schema (heap s) tier ->
  keyedProbe (slotArray schema) (heap s) tier (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush schema) ->
  invoke p (exec p fuel) name [tier;key;j] s=Ok (values,final) ->
  U (count schema (heap s) tier)<nodeCapacity schema /\
  forall a,arr a<>slotArray schema ->
  words (heap final) a=words (appendRecord schema (heap s) tier [key] j (count schema (heap s) tier) key) a.
Proof.
  intros WF Width Tier Layout Probe Lookup Run.
  change (storeProbe schema (heap s) tier (fun _=>true) true key (fnvWord key)=[W 0;W 0;j;d]) in Probe.
  destruct (store_probe_free_slot schema (heap s) tier (fun _=>true) true key (fnvWord key) j d Layout Probe) as [Slot Free].
  apply invoke_body with (fd:=completeWordPush schema) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordPushBody (recordArray schema) (slotArray schema) (countAddress schema)
      (mapS (lvF 4) (growCode (slotArray schema) ExactWord)))
    (State (heap s) (localsInit [tier;key;j]))=Ok (r,last)) in Body.
  pose proof (word_push_frame p fuel schema (State (heap s) (localsInit [tier;key;j]))
    r last WF Width Tier Layout Slot Body) as Frame.
  subst final; exact Frame.
Qed.
Print Assumptions word_call_frame.
End AguaLArenaWordCallFrame.
