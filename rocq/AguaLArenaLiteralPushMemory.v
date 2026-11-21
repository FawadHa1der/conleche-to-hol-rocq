(** The checked shared literal writes are exactly the concrete four-word
    appendRecord memory, including fingerprint slots and the tier count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaLiteralPushHead 
  AguaLArenaLiteralPushSlot AguaLArenaLiteralPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaLiteralPushHead 
  AguaLArenaLiteralPushSlot AguaLArenaLiteralPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushMemory.
Local Opaque U W fnvPair.
Theorem literal_push_memory kind s c g offset generation :
  getZ (words (heap (literalPushRecordState kind (literalPushHeadState s c g))) (tierA 3 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap (literalPushRecordState kind (literalPushHeadState s c g))) (tier0 1)) (U (W 62))=Some generation ->
  heap (literalPushInsertState kind (literalPushHeadState s c g) offset generation)=
    appendRecord (constructorSchema CLit) (heap s) (locals s 0) [kind;locals s 1;locals s 2;locals s 3] (locals s 4) c (locals s 3).
Proof.
  intros Offset Generation.
  cbn [literalPushRecordState literalPushRecordMemory  literalPushHeadState setLoc setHeap heap locals Nat.eqb] in Offset,Generation.
  unfold literalPushRecordMemory in Offset,Generation; cbn [literalPushHeadState setLoc heap locals Nat.eqb] in Offset,Generation.
  rewrite !words_set64_other in Offset by (intro Same; apply (f_equal arr) in Same; discriminate).
  rewrite !words_set64_other in Generation by (intro Same; apply (f_equal arr) in Same; discriminate).
  unfold appendRecord; cbn [writeRecord]; unfold address; cbn [constructorSchema recordWidth recordArray slotArray countAddress].
  rewrite add_zero; unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD; rewrite Offset,Generation.
  reflexivity.
Qed.
Theorem literal_push_final_locals kind s c g offset generation :
  locals (literalPushInsertState kind (literalPushHeadState s c g) offset generation) 5=c /\
  locals (literalPushInsertState kind (literalPushHeadState s c g) offset generation) 8=g /\
  (forall x,(x<5)%nat -> locals (literalPushInsertState kind (literalPushHeadState s c g) offset generation) x=locals s x).
Proof.
  split; [reflexivity|split; [reflexivity|]].
  intros [|[|[|[|[|x]]]]] X; try reflexivity; lia.
Qed.
Print Assumptions literal_push_memory.
End AguaLArenaLiteralPushMemory.
