(** Shared descriptor/ROM/array state survives a concrete command frame
    when its writes are disjoint. Source-local updates leave the heap view
    unchanged; these lemmas derive both facts component by component. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLHeapView AguaLGenObserve AguaLFullObserve
  AguaLTableState AguaLEvaluationFrame.
Import X64 X64Frames X64RegFrame X64FullFrame AguaLHeapView AguaLGenObserve AguaLFullObserve AguaLTableState AguaLEvaluationFrame.
Set Implicit Arguments.
Module AguaLTableStateFrames.
Lemma table_state_regFrame c t w l d u A : TableState c t w l d -> RegFrame A d u -> ~A R15 -> TableState c t w l u.
Proof.
  intros State F Free; constructor.
  - exact (table_projection State).
  - intros a Dom; eapply byteFacts_regFrame; [exact F|exact Free|exact (table_bytes State a Dom)].
  - intros a Dom; eapply wordFacts_regFrame; [exact F|exact Free|exact (table_words State a Dom)].
  - intros g Bound; rewrite (rf_memory F),(descriptor_regFrame _ F Free); exact (table_globals State Bound).
  - exact (table_rom_fit State).
  - rewrite (rf_memory F),(descriptor_regFrame _ F Free); exact (table_rom_data State).
Qed.
Lemma table_safe_regFrame c t w l d u A B : TableSafe c t w l d B -> RegFrame A d u -> ~A R15 -> TableSafe c t w l u B.
Proof.
  intros Safe F Free; constructor.
  - intros a Dom; eapply byteSafe_regFrame; [exact F|exact Free|exact (safe_table_bytes Safe a Dom)].
  - intros a Dom; eapply wordSafe_regFrame; [exact F|exact Free|exact (safe_table_words Safe a Dom)].
  - intros g Bound; rewrite (descriptor_regFrame _ F Free); exact (safe_table_globals Safe Bound).
  - rewrite (descriptor_regFrame _ F Free); exact (safe_table_rom Safe).
Qed.
Theorem table_state_fullFrame c t w l d u A B : TableState c t w l d -> TableSafe c t w l d B ->
  FullFrame A B d u -> ~A R15 -> TableState c t w l u.
Proof.
  intros State Safe F Free; eapply table_state_frame.
  - eapply table_state_regFrame; [exact State|exact (full_register_part F)|exact Free].
  - eapply table_safe_regFrame; [exact Safe|exact (full_register_part F)|exact Free].
  - exact (full_memory_part F).
Qed.
Theorem table_safe_fullFrame c t w l d u A B C : TableSafe c t w l d C -> FullFrame A B d u -> ~A R15 -> TableSafe c t w l u C.
Proof.
  intros Safe F Free; eapply table_safe_frame.
  - eapply table_safe_regFrame; [exact Safe|exact (full_register_part F)|exact Free].
  - exact (full_memory_part F).
Qed.
Theorem table_state_heap c t w l l' d : AguaL.heap l'=AguaL.heap l -> TableState c t w l d -> TableState c t w l' d.
Proof.
  intros Eq State; constructor; try exact (table_projection State); try exact (table_rom_fit State); try exact (table_rom_data State).
  - intros a Dom; destruct (table_bytes State a Dom); constructor; try rewrite Eq; assumption.
  - intros a Dom; destruct (table_words State a Dom); constructor; try rewrite Eq; assumption.
  - intros g Bound; rewrite Eq; exact (table_globals State Bound).
Qed.
Theorem table_safe_heap c t w l l' d A : AguaL.heap l'=AguaL.heap l -> TableSafe c t w l d A -> TableSafe c t w l' d A.
Proof.
  intros Eq Safe; constructor; try exact (safe_table_globals Safe); try exact (safe_table_rom Safe).
  - intros a Dom; unfold ByteSafe; rewrite Eq; exact (safe_table_bytes Safe a Dom).
  - intros a Dom; unfold WordSafe; rewrite Eq; exact (safe_table_words Safe a Dom).
Qed.
Print Assumptions table_state_fullFrame.
Print Assumptions table_state_heap.
End AguaLTableStateFrames.
