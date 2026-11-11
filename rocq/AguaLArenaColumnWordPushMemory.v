(** Connecting checked derived-column word source writes to the exact StoreLib append memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaColumnWordPushHead
  AguaLArenaColumnWordPushSlot AguaLArenaColumnWordPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaColumnWordPushHead
  AguaLArenaColumnWordPushSlot AguaLArenaColumnWordPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushMemory.
Local Opaque U W.
Lemma word_address_one s c : recordWidth s=W 1 -> address s c (W 0)=c.
Proof.
  intro Width; unfold address; rewrite Width,add_zero; apply U_injective.
  rewrite mul_unsigned,one_unsigned,Z.mul_1_r,Z.mod_small; [reflexivity|apply U_range].
Qed.
Theorem column_word_push_memory schema s c g offset generation : SchemaWF schema -> recordWidth schema=W 1 ->
  getZ (words (heap (columnWordPushRecordState (recordArray schema) (columnWordPushHeadState s c g)))
    (tierA (slotArray schema) (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap (columnWordPushRecordState (recordArray schema) (columnWordPushHeadState s c g)))
    (tier0 1)) (U (W 62))=Some generation ->
  heap (columnWordPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnWordPushHeadState s c g) offset generation)=
    appendRecord schema (heap s) (locals s 0) [locals s 1] (locals s 2) c (locals s 1).
Proof.
  intros WF Width Offset Generation.
  cbn [columnWordPushRecordState columnWordPushHeadState setLoc setHeap heap locals Nat.eqb] in Offset,Generation.
  rewrite words_set64_other in Offset by (pose proof (schema_records_slots schema (locals s 0) (locals s 0) WF); congruence).
  rewrite words_set64_other in Generation by (pose proof (schema_records_control schema (locals s 0) WF); congruence).
  unfold appendRecord; cbn [writeRecord]; rewrite word_address_one by exact Width.
  unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD; rewrite Offset,Generation.
  reflexivity.
Qed.
Theorem column_word_push_final_locals schema s c g offset generation :
  locals (columnWordPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnWordPushHeadState s c g) offset generation) 3=c /\
  locals (columnWordPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnWordPushHeadState s c g) offset generation) 10=g.
Proof. split; reflexivity. Qed.
Print Assumptions column_word_push_memory.
End AguaLArenaColumnWordPushMemory.
