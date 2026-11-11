(** Exact pinned StoreLib.pushG: record, occupied slot, key and count writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaWriteRecord.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaWriteRecord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppend.
Definition appendRecord s m t vs j c q :=
  set64
    (set64
      (set64 (writeRecord s t c m (W 0) vs) (tierA (slotArray s) t)
        (slotAddress (slotArray s) m t j) (add (add (slotBase m t) c) (W 1)))
      (tierA (slotArray s) t) (add (slotAddress (slotArray s) m t j) (W 1)) q)
    (tier0 1) (add (countAddress s) (tierBit t)) (add c (W 1)).
Local Opaque U W.
Theorem append_array_frame s m t vs j c q b :
  b<>tierA (recordArray s) t -> b<>tierA (slotArray s) t -> b<>tier0 1 ->
  words (appendRecord s m t vs j c q) b=words m b.
Proof.
  intros R S C; unfold appendRecord; rewrite !words_set64_other by assumption.
  apply write_record_other; exact R.
Qed.
Theorem append_size s m t vs j c q b :
  List.length (words (appendRecord s m t vs j c q) b)=List.length (words m b).
Proof. unfold appendRecord; rewrite !size_set64; apply write_record_size. Qed.
Theorem append_bytes s m t vs j c q b : bytes (appendRecord s m t vs j c q) b=bytes m b.
Proof. unfold appendRecord; cbn [set64 bytes]; apply write_record_bytes. Qed.
Theorem append_globals s m t vs j c q g : globals (appendRecord s m t vs j c q) g=globals m g.
Proof. unfold appendRecord; cbn [set64 globals]; apply write_record_globals. Qed.
Print Assumptions append_size.
End AguaLArenaAppend.
