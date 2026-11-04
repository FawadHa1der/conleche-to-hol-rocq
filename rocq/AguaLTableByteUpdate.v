(** A concrete byte-array store updates the complete finite table state.
    The selected array comes from the actual store theorem; all other heap
    objects are carried by proved memory frames and physical separation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64 X64Frames AguaL AguaLCompileContext AguaLHeapView AguaLTable AguaLTableState.
Import X64 X64Frames AguaLCompileContext AguaLHeapView AguaLTable AguaLTableState.
Set Implicit Arguments.
Module AguaLTableByteUpdate.
Record ByteRestSafe c t w l d a A : Prop := {
  byte_rest_bytes : forall b,dom8 t b=true -> b<>a -> ByteSafe (exprContext c) w l d b A;
  byte_rest_words : forall b,dom64 t b=true -> WordSafe (exprContext c) w l d b A;
  byte_rest_globals : forall g,(g<ng t)%nat -> wordSafe A (descriptor d (globOff t g));
  byte_rest_rom : bytesSafe A (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t))
}.
Lemma byteFacts_other_byte ctx w l d a b i v : b<>a -> ByteFacts ctx w l d b ->
  ByteFacts ctx w (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v)) d b.
Proof.
  intros Other Facts; assert (Eq:Nat.eqb b a=false) by (apply Nat.eqb_neq,Other).
  destruct Facts; constructor; cbn [AguaL.setHeap AguaL.heap AguaL.set8 AguaL.bytes]; try rewrite Eq; assumption.
Qed.
Lemma wordFacts_byte_update ctx w l d a b i v : WordFacts ctx w l d b ->
  WordFacts ctx w (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v)) d b.
Proof. intro Facts; destruct Facts; constructor; assumption. Qed.
Theorem table_byte_update c t w l d u a i v A : TableState c t w l d -> ByteRestSafe c t w l d a A ->
  Frame A d u -> ByteFacts (exprContext c) w (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v)) u a ->
  TableState c t w (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v)) u.
Proof.
  intros State Safe F Updated; constructor.
  - exact (table_projection State).
  - intros b Dom; destruct (Nat.eq_dec b a) as [Eq|Other]; [subst b; exact Updated|].
    apply byteFacts_other_byte; [exact Other|eapply byteFacts_frame; [exact (table_bytes State b Dom)|exact (byte_rest_bytes Safe Dom Other)|exact F]].
  - intros b Dom; apply wordFacts_byte_update; eapply wordFacts_frame;
      [exact (table_words State b Dom)|exact (byte_rest_words Safe b Dom)|exact F].
  - intros g Bound; rewrite (descriptor_read_frame F (byte_rest_globals Safe Bound)); exact (table_globals State Bound).
  - exact (table_rom_fit State).
  - rewrite (descriptor_frame _ F); eapply bytes_frame; [exact F|exact (byte_rest_rom Safe)|exact (table_rom_data State)].
Qed.
Print Assumptions table_byte_update.
End AguaLTableByteUpdate.
