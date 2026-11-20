(** The checked universe-list writes are exactly the concrete three-word
    appendRecord memory, including fingerprint slots and the tier count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaUniverseListPushHead 
  AguaLArenaUniverseListPushSlot AguaLArenaUniverseListPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaGrowHash AguaLArenaUniverseListPushHead 
  AguaLArenaUniverseListPushSlot AguaLArenaUniverseListPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushMemory.
Local Opaque U W fnvPair.
Theorem universe_list_push_memory s c g offset generation :
  getZ (words (heap (universeListPushRecordState (universeListPushHeadState s c g))) (tierA 40 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap (universeListPushRecordState (universeListPushHeadState s c g))) (tier0 1)) (U (W 62))=Some generation ->
  heap (universeListPushInsertState (universeListPushHeadState s c g) offset generation)=
    appendRecord (constructorSchema CLevels) (heap s) (locals s 0) [locals s 1;locals s 2;locals s 3] (locals s 4) c (locals s 3).
Proof.
  intros Offset Generation.
  cbn [universeListPushRecordState universeListPushRecordMemory  universeListPushHeadState setLoc setHeap heap locals Nat.eqb] in Offset,Generation.
  unfold universeListPushRecordMemory in Offset,Generation; cbn [universeListPushHeadState setLoc heap locals Nat.eqb] in Offset,Generation.
  rewrite !words_set64_other in Offset by (intro Same; apply (f_equal arr) in Same; discriminate).
  rewrite !words_set64_other in Generation by (intro Same; apply (f_equal arr) in Same; discriminate).
  unfold appendRecord; cbn [writeRecord]; unfold address; cbn [constructorSchema recordWidth recordArray slotArray countAddress].
  rewrite add_zero; unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD; rewrite Offset,Generation.
  reflexivity.
Qed.
Theorem universe_list_push_final_locals s c g offset generation :
  locals (universeListPushInsertState (universeListPushHeadState s c g) offset generation) 5=c /\
  locals (universeListPushInsertState (universeListPushHeadState s c g) offset generation) 15=g /\
  (forall x,(x<5)%nat -> locals (universeListPushInsertState (universeListPushHeadState s c g) offset generation) x=locals s x).
Proof.
  split; [reflexivity|split; [reflexivity|]].
  intros [|[|[|[|[|[|x]]]]]] X; try reflexivity; lia.
Qed.
Print Assumptions universe_list_push_memory.
End AguaLArenaUniverseListPushMemory.
