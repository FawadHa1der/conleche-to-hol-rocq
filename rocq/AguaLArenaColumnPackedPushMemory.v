(** Connecting checked packed-pair source writes to the exact StoreLib append memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaPackKey AguaLArenaColumnPackedPushHead
  AguaLArenaColumnPackedPushSlot AguaLArenaColumnPackedPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaPackKey AguaLArenaColumnPackedPushHead
  AguaLArenaColumnPackedPushSlot AguaLArenaColumnPackedPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedPushMemory.
Local Opaque U W.
Lemma word_address_one s c : recordWidth s=W 1 -> address s c (W 0)=c.
Proof.
  intro Width; unfold address; rewrite Width,add_zero; apply U_injective.
  rewrite mul_unsigned,one_unsigned,Z.mul_1_r,Z.mod_small; [reflexivity|apply U_range].
Qed.
Theorem column_packed_push_memory schema s c g offset generation : SchemaWF schema -> recordWidth schema=W 1 ->
  getZ (words (heap (columnPackedPushRecordState (recordArray schema) (columnPackedPushHeadState s c g)))
    (tierA (slotArray schema) (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap (columnPackedPushRecordState (recordArray schema) (columnPackedPushHeadState s c g)))
    (tier0 1)) (U (W 62))=Some generation ->
  heap (columnPackedPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnPackedPushHeadState s c g) offset generation)=
    appendRecord schema (heap s) (locals s 0) [packKey (locals s 1) (locals s 2)] (locals s 3) c (packKey (locals s 1) (locals s 2)).
Proof.
  intros WF Width Offset Generation.
  cbn [columnPackedPushRecordState columnPackedPushHeadState setLoc setHeap heap locals Nat.eqb] in Offset,Generation.
  rewrite words_set64_other in Offset by (pose proof (schema_records_slots schema (locals s 0) (locals s 0) WF); congruence).
  rewrite words_set64_other in Generation by (pose proof (schema_records_control schema (locals s 0) WF); congruence).
  unfold appendRecord; cbn [writeRecord]; rewrite word_address_one by exact Width.
  unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD; rewrite Offset,Generation.
  reflexivity.
Qed.
Theorem column_packed_push_final_locals schema s c g offset generation :
  locals (columnPackedPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnPackedPushHeadState s c g) offset generation) 4=c /\
  locals (columnPackedPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnPackedPushHeadState s c g) offset generation) 12=g.
Proof. split; reflexivity. Qed.
Print Assumptions column_packed_push_memory.
End AguaLArenaColumnPackedPushMemory.
