(** Physical separation depends on array extents, not stored values. The
    source interpreter's proved size preservation therefore carries the
    shared heap/table separation facts through stores, copies and calls. *)
From ConLeche Require Import AguaL AguaLBceFacts AguaLHeapView AguaLTableState AguaLTableByteUpdate AguaLTableWordUpdate.
Import AguaLBceFacts AguaLHeapView AguaLTableState AguaLTableByteUpdate AguaLTableWordUpdate.
Set Implicit Arguments.
Module AguaLTableSeparationSizes.
Lemma byte_safe_sizes ctx w l l' d a A : SameSizes l l' -> ByteSafe ctx w l d a A -> ByteSafe ctx w l' d a A.
Proof.
  intros [Bytes Words] [Len [Base Contents]]; split; [exact Len|split; [exact Base|]].
  intros j Bound; apply Contents; rewrite <-Bytes; exact Bound.
Qed.
Lemma word_safe_sizes ctx w l l' d a A : SameSizes l l' -> WordSafe ctx w l d a A -> WordSafe ctx w l' d a A.
Proof.
  intros [Bytes Words] [Len [Half [Base Contents]]]; split; [exact Len|split; [exact Half|split; [exact Base|]]].
  intros j Bound; apply Contents; rewrite <-Words; exact Bound.
Qed.
Theorem table_safe_sizes c t w l l' d A : SameSizes l l' -> TableSafe c t w l d A -> TableSafe c t w l' d A.
Proof.
  intros Sizes Safe; constructor.
  - intros a Dom; eapply byte_safe_sizes; [exact Sizes|exact (safe_table_bytes Safe a Dom)].
  - intros a Dom; eapply word_safe_sizes; [exact Sizes|exact (safe_table_words Safe a Dom)].
  - exact (safe_table_globals Safe).
  - exact (safe_table_rom Safe).
Qed.
Theorem byte_rest_safe_sizes c t w l l' d a A : SameSizes l l' -> ByteRestSafe c t w l d a A -> ByteRestSafe c t w l' d a A.
Proof.
  intros Sizes Safe; constructor.
  - intros b Dom Other; eapply byte_safe_sizes; [exact Sizes|exact (byte_rest_bytes Safe Dom Other)].
  - intros b Dom; eapply word_safe_sizes; [exact Sizes|exact (byte_rest_words Safe b Dom)].
  - exact (byte_rest_globals Safe).
  - exact (byte_rest_rom Safe).
Qed.
Theorem word_rest_safe_sizes c t w l l' d a A : SameSizes l l' -> WordRestSafe c t w l d a A -> WordRestSafe c t w l' d a A.
Proof.
  intros Sizes Safe; constructor.
  - intros b Dom; eapply byte_safe_sizes; [exact Sizes|exact (word_rest_bytes Safe b Dom)].
  - intros b Dom Other; eapply word_safe_sizes; [exact Sizes|exact (word_rest_words Safe Dom Other)].
  - exact (word_rest_globals Safe).
  - exact (word_rest_rom Safe).
Qed.
Print Assumptions table_safe_sizes.
End AguaLTableSeparationSizes.
