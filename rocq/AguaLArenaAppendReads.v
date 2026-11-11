(** Exact control and slot observations after the record append. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaAppend.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaWriteRecord AguaLArenaAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendReads.
Local Opaque U W add mul.
Theorem append_control s m t vs j c q x : SchemaWF s -> U t<2 ->
  readWord (appendRecord s m t vs j c q) (tier0 1) x=
    if eqb (add (countAddress s) t) x && bound (add (countAddress s) t) (words m (tier0 1))
    then add c (W 1) else readWord m (tier0 1) x.
Proof.
  intros WF Tier; unfold appendRecord; rewrite read_word_set64,tier_eq_refl,tier_bit_small by exact Tier.
  cbn [andb]; unfold bound; rewrite !size_set64,write_record_size.
  rewrite !read_word_set64_other by (pose proof (schema_slots_control s t WF); congruence).
  unfold readWord; rewrite write_record_other by (pose proof (schema_records_control s t WF); congruence).
  reflexivity.
Qed.
Theorem append_slot_read s m t vs j c q x : SchemaWF s ->
  readWord (appendRecord s m t vs j c q) (tierA (slotArray s) t) x=
    if eqb (add (slotAddress (slotArray s) m t j) (W 1)) x &&
        bound (add (slotAddress (slotArray s) m t j) (W 1)) (words m (tierA (slotArray s) t))
    then q else if eqb (slotAddress (slotArray s) m t j) x &&
        bound (slotAddress (slotArray s) m t j) (words m (tierA (slotArray s) t))
    then add (add (slotBase m t) c) (W 1) else readWord m (tierA (slotArray s) t) x.
Proof.
  intro WF; unfold appendRecord.
  rewrite read_word_set64_other by (apply schema_slots_control; exact WF).
  rewrite !read_word_set64,!tier_eq_refl; cbn [andb].
  unfold bound; rewrite !size_set64,!write_record_size.
  unfold readWord; rewrite write_record_other by (pose proof (schema_records_slots s t t WF); congruence).
  reflexivity.
Qed.
Theorem append_record_array s m t vs j c q : SchemaWF s ->
  words (appendRecord s m t vs j c q) (tierA (recordArray s) t)=
    words (writeRecord s t c m (W 0) vs) (tierA (recordArray s) t).
Proof.
  intro WF; unfold appendRecord; rewrite !words_set64_other;
    try (apply schema_records_control; exact WF); try (apply schema_records_slots; exact WF); reflexivity.
Qed.
Theorem append_slot_other s m t u vs j c q : SchemaWF s -> U t<2 -> U u<2 -> t<>u ->
  words (appendRecord s m t vs j c q) (tierA (slotArray s) u)=words m (tierA (slotArray s) u).
Proof.
  intros WF T V Different; apply append_array_frame.
  - pose proof (schema_records_slots s t u WF); congruence.
  - intro Same; apply Different; symmetry; apply tier_array_injective with (a:=slotArray s); assumption.
  - apply schema_slots_control; exact WF.
Qed.
Print Assumptions append_slot_read.
End AguaLArenaAppendReads.
