(** The checked numeric-name writes are exactly the concrete two-word
    appendRecord memory, including fingerprint slots and the tier count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaNumberPushHead AguaLArenaNumberPushHash
  AguaLArenaNumberPushSlot AguaLArenaNumberPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaNumberPushHead AguaLArenaNumberPushHash
  AguaLArenaNumberPushSlot AguaLArenaNumberPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushMemory.
Local Opaque U W fnvPair.
Theorem number_push_memory s c g offset generation :
  getZ (words (heap (numberPushRecordState (numberPushHeadState s c g))) (tierA 38 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap (numberPushRecordState (numberPushHeadState s c g))) (tier0 1)) (U (W 62))=Some generation ->
  heap (numberPushInsertState (numberPushHeadState s c g) offset generation)=
    appendRecord (constructorSchema CNum) (heap s) (locals s 0) [locals s 1;locals s 2] (locals s 3) c (fnvPair (locals s 1) (locals s 2)).
Proof.
  intros Offset Generation.
  cbn [numberPushRecordState numberPushRecordMemory numberPushHashState numberPushHeadState setLoc setHeap heap locals Nat.eqb] in Offset,Generation.
  unfold numberPushRecordMemory in Offset,Generation; cbn [numberPushHeadState setLoc heap locals Nat.eqb] in Offset,Generation.
  rewrite !words_set64_other in Offset by (intro Same; apply (f_equal arr) in Same; discriminate).
  rewrite !words_set64_other in Generation by (intro Same; apply (f_equal arr) in Same; discriminate).
  unfold appendRecord; cbn [writeRecord]; unfold address; cbn [constructorSchema recordWidth recordArray slotArray countAddress].
  rewrite add_zero; unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD; rewrite Offset,Generation.
  reflexivity.
Qed.
Theorem number_push_final_locals s c g offset generation :
  locals (numberPushInsertState (numberPushHeadState s c g) offset generation) 4=c /\
  locals (numberPushInsertState (numberPushHeadState s c g) offset generation) 7=g /\
  (forall x,(x<4)%nat -> locals (numberPushInsertState (numberPushHeadState s c g) offset generation) x=locals s x).
Proof.
  split; [reflexivity|split; [reflexivity|]].
  intros [|[|[|[|x]]]] X; try reflexivity; lia.
Qed.
Print Assumptions number_push_memory.
End AguaLArenaNumberPushMemory.
