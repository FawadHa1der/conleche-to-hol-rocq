(** Combine a separated temporary spill region with a concrete heap-write
    region. These union lemmas expose the exact physical frame used by the
    store instructions rather than assuming post-state representation. *)
From ConLeche Require Import X64Frames AguaLHeapView AguaLTableState AguaLTableByteUpdate AguaLTableWordUpdate AguaLWFLeafSafe.
Import X64Frames AguaLHeapView AguaLTableState AguaLTableByteUpdate AguaLTableWordUpdate AguaLWFLeafSafe.
Set Implicit Arguments.
Module AguaLHeapWriteRegions.
Lemma local_safe_union c d A B : LocalsSafe c d A -> LocalsSafe c d B -> LocalsSafe c d (union A B).
Proof. intros SA SB x X Alloc i I [Q|Q]; [exact (SA x X Alloc i I Q)|exact (SB x X Alloc i I Q)]. Qed.
Lemma byte_safe_union ctx w l d a A B : ByteSafe ctx w l d a A -> ByteSafe ctx w l d a B -> ByteSafe ctx w l d a (union A B).
Proof.
  intros [AL [AB AC]] [BL [BB BC]]; split; [intros i I [Q|Q]; [exact (AL i I Q)|exact (BL i I Q)]|split].
  - intros i I [Q|Q]; [exact (AB i I Q)|exact (BB i I Q)].
  - intros i I [Q|Q]; [exact (AC i I Q)|exact (BC i I Q)].
Qed.
Lemma word_safe_union ctx w l d a A B : WordSafe ctx w l d a A -> WordSafe ctx w l d a B -> WordSafe ctx w l d a (union A B).
Proof.
  intros [AL [AH [AB AC]]] [BL [BH [BB BC]]]; split; [intros i I [Q|Q]; [exact (AL i I Q)|exact (BL i I Q)]|split].
  - intros i I [Q|Q]; [exact (AH i I Q)|exact (BH i I Q)].
  - split; [intros i I [Q|Q]; [exact (AB i I Q)|exact (BB i I Q)]|].
    intros j J i I [Q|Q]; [exact (AC j J i I Q)|exact (BC j J i I Q)].
Qed.
Theorem byte_rest_union c t w l d a A B : TableSafe c t w l d A -> ByteRestSafe c t w l d a B -> ByteRestSafe c t w l d a (union A B).
Proof.
  intros SA SB; constructor.
  - intros b Dom Other; apply byte_safe_union; [exact (safe_table_bytes SA b Dom)|exact (byte_rest_bytes SB Dom Other)].
  - intros b Dom; apply word_safe_union; [exact (safe_table_words SA b Dom)|exact (byte_rest_words SB b Dom)].
  - intros g G i I [Q|Q]; [exact (safe_table_globals SA G I Q)|exact (byte_rest_globals SB G I Q)].
  - intros i I [Q|Q]; [exact (safe_table_rom SA I Q)|exact (byte_rest_rom SB I Q)].
Qed.
Theorem word_rest_union c t w l d a A B : TableSafe c t w l d A -> WordRestSafe c t w l d a B -> WordRestSafe c t w l d a (union A B).
Proof.
  intros SA SB; constructor.
  - intros b Dom; apply byte_safe_union; [exact (safe_table_bytes SA b Dom)|exact (word_rest_bytes SB b Dom)].
  - intros b Dom Other; apply word_safe_union; [exact (safe_table_words SA b Dom)|exact (word_rest_words SB Dom Other)].
  - intros g G i I [Q|Q]; [exact (safe_table_globals SA G I Q)|exact (word_rest_globals SB G I Q)].
  - intros i I [Q|Q]; [exact (safe_table_rom SA I Q)|exact (word_rest_rom SB I Q)].
Qed.
Print Assumptions byte_rest_union.
Print Assumptions word_rest_union.
End AguaLHeapWriteRegions.
