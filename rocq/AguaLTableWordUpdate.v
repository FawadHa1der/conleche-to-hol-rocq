(** Carry the complete finite table representation through actual word,
    packed-word and copy writes using source write domains and concrete
    machine frames. Only the selected array's new contents need updating. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLBceFacts AguaLCompileContext AguaLArrayMemory
  AguaLHeapView AguaLHeapWrites AguaLGenObserve AguaLFullObserve AguaLWordHeapStore AguaLTable AguaLTableState AguaLHeapUpdateDomains.
Import X64 X64Frames X64RegFrame X64FullFrame AguaLBceFacts AguaLCompileContext AguaLArrayMemory
  AguaLHeapView AguaLHeapWrites AguaLGenObserve AguaLFullObserve AguaLWordHeapStore AguaLTable AguaLTableState AguaLHeapUpdateDomains.
Set Implicit Arguments.
Module AguaLTableWordUpdate.
Record WordRestSafe c t w l d a B : Prop := {
  word_rest_bytes : forall b,dom8 t b=true -> ByteSafe (exprContext c) w l d b B;
  word_rest_words : forall b,dom64 t b=true -> b<>a -> WordSafe (exprContext c) w l d b B;
  word_rest_globals : forall g,(g<ng t)%nat -> wordSafe B (descriptor d (globOff t g));
  word_rest_rom : bytesSafe B (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t))
}.
Lemma byteFacts_full_frame ctx w l d u a A B : ByteFacts ctx w l d a -> ByteSafe ctx w l d a B ->
  FullFrame A B d u -> ~A R15 -> ByteFacts ctx w l u a.
Proof.
  intros Facts Safe F Free; eapply byteFacts_frame.
  - eapply byteFacts_regFrame; [exact (full_register_part F)|exact Free|exact Facts].
  - eapply byteSafe_regFrame; [exact (full_register_part F)|exact Free|exact Safe].
  - exact (full_memory_part F).
Qed.
Lemma wordFacts_full_frame ctx w l d u a A B : WordFacts ctx w l d a -> WordSafe ctx w l d a B ->
  FullFrame A B d u -> ~A R15 -> WordFacts ctx w l u a.
Proof.
  intros Facts Safe F Free; eapply wordFacts_frame.
  - eapply wordFacts_regFrame; [exact (full_register_part F)|exact Free|exact Facts].
  - eapply wordSafe_regFrame; [exact (full_register_part F)|exact Free|exact Safe].
  - exact (full_memory_part F).
Qed.
Lemma byteFacts_same_array ctx w l l' d a : AguaL.bytes (AguaL.heap l') a=AguaL.bytes (AguaL.heap l) a ->
  ByteFacts ctx w l d a -> ByteFacts ctx w l' d a.
Proof. intros Eq Facts; destruct Facts; constructor; try rewrite Eq; assumption. Qed.
Lemma wordFacts_same_array ctx w l l' d a : AguaL.words (AguaL.heap l') a=AguaL.words (AguaL.heap l) a ->
  WordFacts ctx w l d a -> WordFacts ctx w l' d a.
Proof. intros Eq Facts; destruct Facts; constructor; try rewrite Eq; assumption. Qed.
Theorem table_word_update c t w l l' d u a A B : TableState c t w l d -> WordRestSafe c t w l d a B ->
  FullFrame A B d u -> ~A R15 -> WordHeapUpdate (AguaL.heap l) (AguaL.heap l') a ->
  WordFacts (exprContext c) w l' u a -> TableState c t w l' u.
Proof.
  intros State Safe F Free Source Updated; constructor.
  - exact (table_projection State).
  - intros b Dom; eapply byteFacts_same_array; [exact (word_update_bytes Source b)|].
    eapply byteFacts_full_frame; [exact (table_bytes State b Dom)|exact (word_rest_bytes Safe b Dom)|exact F|exact Free].
  - intros b Dom; destruct (AguaL.tierEq b a) eqn:Eq.
    + apply tierEq_eq in Eq; subst b; exact Updated.
    + assert (Other:b<>a) by (intro E; subst b; rewrite tierEq_self in Eq; discriminate).
      eapply wordFacts_same_array; [exact (word_update_other Source Other)|].
      eapply wordFacts_full_frame; [exact (table_words State b Dom)|exact (word_rest_words Safe Dom Other)|exact F|exact Free].
  - intros g Bound; rewrite (descriptor_read_full_frame F Free (word_rest_globals Safe Bound)),(word_update_globals Source g);
      exact (table_globals State Bound).
  - exact (table_rom_fit State).
  - rewrite (descriptor_full_frame _ F Free); intros j b At; rewrite (full_memory F).
    + exact (table_rom_data State j At).
    + apply (word_rest_rom Safe); apply nth_error_Some; rewrite At; discriminate.
Qed.
Print Assumptions table_word_update.
End AguaLTableWordUpdate.
