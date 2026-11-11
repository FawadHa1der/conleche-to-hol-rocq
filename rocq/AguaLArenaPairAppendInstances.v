(** Packed and separate pair append preserve both full logical tables with
    all representation and key/hash obligations discharged. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaKeyedProbe
  AguaLArenaPackKey AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPairAppendContracts AguaLArenaPairAppendStore.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaKeyedProbe
  AguaLArenaPackKey AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPairAppendContracts AguaLArenaPairAppendStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairAppendInstances.
Local Opaque U W packKey.
Theorem packed_append_persistent D kind schema hashKey m persistent scratch a b j d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> U a<4294967296 -> U b<4294967296 ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey m false persistent scratch ->
  keyedProbe (slotArray schema) m (W 0) (hashKey a b) (packKey a b)=[W 0;W 0;j;d] -> PushRoom schema m (W 0) ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey
    (appendRecord schema m (W 0) [packKey a b] j (count schema m (W 0)) (packKey a b)) false
    (push pairEq persistent (a,b) dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch.
Proof.
  intros WF Width A B Rel Probe Room.
  exact (pair_append_persistent D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey m 
    persistent scratch a b [packKey a b] j d dd WF A B
    (packed_access_frame schema ltac:(rewrite Width; change (0<1); lia)) Rel
    (packed_new_record schema hashKey m a b WF Width A B) Probe Room ltac:(rewrite Width; reflexivity)).
Qed.
Print Assumptions packed_append_persistent.
Theorem packed_append_scratch D kind schema hashKey m on persistent scratch a b j d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> U a<4294967296 -> U b<4294967296 ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey m on persistent scratch ->
  keyedProbe (slotArray schema) m (W 1) (hashKey a b) (packKey a b)=[W 0;W 0;j;d] -> PushRoom schema m (W 1) ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey
    (appendRecord schema m (W 1) [packKey a b] j (count schema m (W 1)) (packKey a b)) on
    persistent (push pairEq scratch (a,b) dd (decode (makeHandle schema (W 1) (count schema m (W 1))))).
Proof.
  intros WF Width A B Rel Probe Room.
  exact (pair_append_scratch D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey m on 
    persistent scratch a b [packKey a b] j d dd WF A B
    (packed_access_frame schema ltac:(rewrite Width; change (0<1); lia)) Rel
    (packed_new_record schema hashKey m a b WF Width A B) Probe Room ltac:(rewrite Width; reflexivity)).
Qed.
Print Assumptions packed_append_scratch.
Theorem separate_append_persistent D kind schema hashKey m persistent scratch a b j d dd :
  SchemaWF schema -> recordWidth schema=W 2 -> U a<4294967296 -> U b<4294967296 ->
  PairStore D kind schema (separateFieldLow schema) (separateFieldHigh schema) hashKey m false persistent scratch ->
  keyedProbe (slotArray schema) m (W 0) (hashKey a b) (packKey a b)=[W 0;W 0;j;d] -> PushRoom schema m (W 0) ->
  PairStore D kind schema (separateFieldLow schema) (separateFieldHigh schema) hashKey
    (appendRecord schema m (W 0) [a;b] j (count schema m (W 0)) (packKey a b)) false
    (push pairEq persistent (a,b) dd (decode (makeHandle schema (W 0) (count schema m (W 0))))) scratch.
Proof.
  intros WF Width A B Rel Probe Room.
  exact (pair_append_persistent D kind schema (separateFieldLow schema) (separateFieldHigh schema) hashKey m 
    persistent scratch a b [a;b] j d dd WF A B
    (separate_access_frame schema ltac:(rewrite Width; change (1<2); lia)) Rel
    (separate_new_record schema hashKey m a b WF Width A B) Probe Room ltac:(rewrite Width; reflexivity)).
Qed.
Print Assumptions separate_append_persistent.
Theorem separate_append_scratch D kind schema hashKey m on persistent scratch a b j d dd :
  SchemaWF schema -> recordWidth schema=W 2 -> U a<4294967296 -> U b<4294967296 ->
  PairStore D kind schema (separateFieldLow schema) (separateFieldHigh schema) hashKey m on persistent scratch ->
  keyedProbe (slotArray schema) m (W 1) (hashKey a b) (packKey a b)=[W 0;W 0;j;d] -> PushRoom schema m (W 1) ->
  PairStore D kind schema (separateFieldLow schema) (separateFieldHigh schema) hashKey
    (appendRecord schema m (W 1) [a;b] j (count schema m (W 1)) (packKey a b)) on
    persistent (push pairEq scratch (a,b) dd (decode (makeHandle schema (W 1) (count schema m (W 1))))).
Proof.
  intros WF Width A B Rel Probe Room.
  exact (pair_append_scratch D kind schema (separateFieldLow schema) (separateFieldHigh schema) hashKey m on 
    persistent scratch a b [a;b] j d dd WF A B
    (separate_access_frame schema ltac:(rewrite Width; change (1<2); lia)) Rel
    (separate_new_record schema hashKey m a b WF Width A B) Probe Room ltac:(rewrite Width; reflexivity)).
Qed.
Print Assumptions separate_append_scratch.
End AguaLArenaPairAppendInstances.
