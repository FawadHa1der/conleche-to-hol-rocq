(** Source storage writes are exactly the two-word append memory used by
    the complete triple-store theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
 AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode
 AguaLArenaTriplePushCode AguaLArenaTriplePushHead AguaLArenaTriplePushHash AguaLArenaTriplePushSlot AguaLArenaTriplePushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
 AguaLArenaWriteRecord AguaLArenaAppend AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode
 AguaLArenaTriplePushCode AguaLArenaTriplePushHead AguaLArenaTriplePushHash AguaLArenaTriplePushSlot AguaLArenaTriplePushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushMemory.
Local Opaque U W fnvTriple.
Theorem triple_push_memory kind s c g offset generation:
 getZ(words(heap(triplePushRecordState kind(triplePushHeadState s c g)))(tierA(tripleSlotArray kind)(locals s 0)))(U(W 1))=Some offset->
 getZ(words(heap(triplePushRecordState kind(triplePushHeadState s c g)))(tier0 1))(U(W 62))=Some generation->
 heap(triplePushInsertState kind(triplePushHeadState s c g)offset generation)=
 appendRecord(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)
 (tripleValues kind(locals s 1)(locals s 2)(locals s 3))(locals s 4)c(fnvTriple(locals s 1)(locals s 2)(locals s 3)).
Proof.
 intros Offset Generation;destruct kind;
 cbn[triplePushRecordState triplePushRecordMemory triplePushHashState triplePushHeadState setLoc setHeap heap locals Nat.eqb]in Offset,Generation;
 unfold triplePushRecordMemory in Offset,Generation;cbn[triplePushHeadState setLoc heap locals Nat.eqb]in Offset,Generation;
 rewrite !words_set64_other in Offset by(intro Same;apply(f_equal arr)in Same;discriminate);
 rewrite !words_set64_other in Generation by(intro Same;apply(f_equal arr)in Same;discriminate);
 unfold appendRecord,tripleValues;cbn[writeRecord];unfold address;
 cbn[tripleExprConstructor constructorSchema recordWidth recordArray slotArray countAddress tripleSlotArray tripleRecordArray]in *;
 rewrite add_zero;unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD;rewrite Offset,Generation;reflexivity.
Qed.
End AguaLArenaTriplePushMemory.
Print Assumptions AguaLArenaTriplePushMemory.triple_push_memory.
