(** The checked string-name writes are exactly the concrete four-word
    appendRecord memory, including fingerprint slots and the tier count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaStringPushHead 
  AguaLArenaStringPushSlot AguaLArenaStringPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaStringPushHead 
  AguaLArenaStringPushSlot AguaLArenaStringPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushMemory.
Local Opaque U W fnvPair.
Theorem string_push_memory s c g offset generation :
  getZ (words (heap (stringPushRecordState (stringPushHeadState s c g))) (tierA 36 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap (stringPushRecordState (stringPushHeadState s c g))) (tier0 1)) (U (W 62))=Some generation ->
  heap (stringPushInsertState (stringPushHeadState s c g) offset generation)=
    appendRecord (constructorSchema CStr) (heap s) (locals s 0) [locals s 1;locals s 2;locals s 3;locals s 4] (locals s 5) c (locals s 4).
Proof.
  intros Offset Generation.
  cbn [stringPushRecordState stringPushRecordMemory  stringPushHeadState setLoc setHeap heap locals Nat.eqb] in Offset,Generation.
  unfold stringPushRecordMemory in Offset,Generation; cbn [stringPushHeadState setLoc heap locals Nat.eqb] in Offset,Generation.
  rewrite !words_set64_other in Offset by (intro Same; apply (f_equal arr) in Same; discriminate).
  rewrite !words_set64_other in Generation by (intro Same; apply (f_equal arr) in Same; discriminate).
  unfold appendRecord; cbn [writeRecord]; unfold address; cbn [constructorSchema recordWidth recordArray slotArray countAddress].
  rewrite add_zero; unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD; rewrite Offset,Generation.
  reflexivity.
Qed.
Theorem string_push_final_locals s c g offset generation :
  locals (stringPushInsertState (stringPushHeadState s c g) offset generation) 6=c /\
  locals (stringPushInsertState (stringPushHeadState s c g) offset generation) 9=g /\
  (forall x,(x<6)%nat -> locals (stringPushInsertState (stringPushHeadState s c g) offset generation) x=locals s x).
Proof.
  split; [reflexivity|split; [reflexivity|]].
  intros [|[|[|[|[|[|x]]]]]] X; try reflexivity; lia.
Qed.
Print Assumptions string_push_memory.
End AguaLArenaStringPushMemory.
