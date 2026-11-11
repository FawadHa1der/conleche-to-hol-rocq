(** Actual successful packed-pair push calls preserve the store and restore all
    caller locals, including calls whose insertion triggers complete growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaPackedPushCode AguaLArenaPackedPushBody.
Import ListNotations X64Words AguaL AguaLStage AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaPackedPushCode AguaLArenaPackedPushBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedPushInvoke.
Local Opaque U W add mul sub.
Definition completePackedPush schema := exactPackedPush (recordArray schema) (slotArray schema) (countAddress schema) (W (nodeCapacity schema))
  (mapS (lvF 5) (growCode (slotArray schema) ExactPair)).
Theorem packed_push_persistent p name fuel D kind schema s a b j d dd values final persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> U a<4294967296 -> U b<4294967296 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePackedPush schema) -> invoke p (exec p fuel) name [W 0;a;b;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 0)] /\ locals final=locals s /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) false
    (push pairEq persistent (a,b) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width A B Rel Probe Lookup Run; apply invoke_body with (fd:=completePackedPush schema) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (packedPushBody (recordArray schema) (slotArray schema) (countAddress schema) (W (nodeCapacity schema))
    (mapS (lvF 5) (growCode (slotArray schema) ExactPair))) (State (heap s) (localsInit [W 0;a;b;j]))=Ok (r,last)) in Body.
  destruct (packed_push_body_persistent p fuel D kind schema (W (nodeCapacity schema)) (State (heap s) (localsInit [W 0;a;b;j])) r last
    persistent scratch d dd WF Width ltac:(unfold nodeCapacity; destruct (wideRecords schema); reflexivity) A B eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Theorem packed_push_scratch p name fuel D kind schema s a b j d dd values final on persistent scratch :
  SchemaWF schema -> recordWidth schema=W 1 -> U a<4294967296 -> U b<4294967296 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePackedPush schema) -> invoke p (exec p fuel) name [W 1;a;b;j] s=Ok (values,final) ->
  values=[count schema (heap s) (W 1)] /\ locals final=locals s /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) on
    persistent (push pairEq scratch (a,b) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width A B Rel Probe Lookup Run; apply invoke_body with (fd:=completePackedPush schema) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (packedPushBody (recordArray schema) (slotArray schema) (countAddress schema) (W (nodeCapacity schema))
    (mapS (lvF 5) (growCode (slotArray schema) ExactPair))) (State (heap s) (localsInit [W 1;a;b;j]))=Ok (r,last)) in Body.
  destruct (packed_push_body_scratch p fuel D kind schema (W (nodeCapacity schema)) (State (heap s) (localsInit [W 1;a;b;j])) r last
    on persistent scratch d dd WF Width ltac:(unfold nodeCapacity; destruct (wideRecords schema); reflexivity) A B eq_refl Rel Probe Body) as [Signal Store].
  subst r; cbn [retVal] in Values; split; [exact Values|]; subst final; split; [reflexivity|exact Store].
Qed.
Print Assumptions packed_push_persistent.
Print Assumptions packed_push_scratch.
End AguaLArenaPackedPushInvoke.
