(** The real packed pair push call has the exact append footprint. Its
    insertion slot and index bounds are derived from successful execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema
  AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree
  AguaLArenaPackKey AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPairColumnCode
  AguaLArenaColumnPackedPushCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnFrames.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaSchema AguaLArenaRelation
  AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaStoreProbeFree AguaLArenaPackKey
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPairColumnCode
  AguaLArenaColumnPackedPushCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairColumnCallFrame.
Local Opaque U W.
Theorem pair_column_call_frame p name fuel schema col table s tier a b j d values final :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  U tier<2 -> TierLayout schema (heap s) tier ->
  keyedProbe (slotArray schema) (heap s) tier (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush schema col table) ->
  invoke p (exec p fuel) name [tier;a;b;j] s=Ok (values,final) ->
  U (count schema (heap s) tier)<nodeCapacity schema /\
  forall x,arr x<>col -> arr x<>slotArray schema ->
  words (heap final) x=words (appendRecord schema (heap s) tier [packKey a b] j (count schema (heap s) tier) (packKey a b)) x.
Proof.
  intros WF Width C R S Tier Layout Probe Lookup Run.
  change (storeProbe schema (heap s) tier (fun _=>true) true (packKey a b) (fnvPair a b)=[W 0;W 0;j;d]) in Probe.
  destruct (store_probe_free_slot schema (heap s) tier (fun _=>true) true (packKey a b) (fnvPair a b) j d Layout Probe) as [Slot Free].
  apply invoke_body with (fd:=completePairColumnPush schema col table) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (Seq (pairColumnRead table)
    (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) (W (nodeCapacity schema)) col
      (mapS (lvF 10) (growCode (slotArray schema) ExactPair))))
    (State (heap s) (localsInit [tier;a;b;j]))=Ok (r,last)) in Body.
  pose proof (pair_column_frames p fuel schema (W (nodeCapacity schema)) col table
    (State (heap s) (localsInit [tier;a;b;j])) r last WF Width
    ltac:(unfold nodeCapacity; destruct (wideRecords schema); reflexivity) C R S Tier Layout Slot Body) as Frame.
  subst final; exact Frame.
Qed.
Print Assumptions pair_column_call_frame.
End AguaLArenaPairColumnCallFrame.
