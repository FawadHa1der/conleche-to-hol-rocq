(** A global-cell write preserves all declared arrays, other globals and
    ROM. Its table update is reconstructed from the real store result. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLCompileContext AguaLHeapView AguaLTable AguaLTableState
  AguaLGlobalCommand AguaLTableWordUpdate AguaLHeapWriteRegions.
Import ListNotations X64Words X64 X64Frames AguaLCompileContext AguaLHeapView AguaLTable AguaLTableState
  AguaLGlobalCommand AguaLTableWordUpdate AguaLHeapWriteRegions.
Set Implicit Arguments.
Module AguaLTableGlobalUpdate.
Record GlobalRestSafe c t w l d g A : Prop := {
  global_rest_bytes : forall a,dom8 t a=true -> ByteSafe (exprContext c) w l d a A;
  global_rest_words : forall a,dom64 t a=true -> WordSafe (exprContext c) w l d a A;
  global_rest_globals : forall h,(h<ng t)%nat -> h<>g -> wordSafe A (descriptor d (globOff t h));
  global_rest_rom : bytesSafe A (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t))
}.
Theorem global_rest_union c t w l d g A B : TableSafe c t w l d A -> GlobalRestSafe c t w l d g B ->
  GlobalRestSafe c t w l d g (union A B).
Proof.
  intros SA SB; constructor.
  - intros a Dom; apply byte_safe_union; [exact (safe_table_bytes SA a Dom)|exact (global_rest_bytes SB a Dom)].
  - intros a Dom; apply word_safe_union; [exact (safe_table_words SA a Dom)|exact (global_rest_words SB a Dom)].
  - intros h H Other j J [Q|Q]; [exact (safe_table_globals SA H J Q)|exact (global_rest_globals SB H Other J Q)].
  - intros j J [Q|Q]; [exact (safe_table_rom SA J Q)|exact (global_rest_rom SB J Q)].
Qed.
Theorem table_global_update c t w l d u g e v : TableState c t w l d ->
  GlobalRestSafe c t w l d g (union (AguaLExprContract.AguaLExprContract.footprint (exprContext c) d e 0)
    (region (descriptor d (tGlobal (tab c) g)) 8)) -> GlobalResult c l d g e v u ->
  TableState c t w (AguaL.setHeap l (AguaL.setGlobal (AguaL.heap l) g v)) u.
Proof.
  intros State Safe Result; pose proof (global_result_frame Result) as F; constructor.
  - exact (table_projection State).
  - intros a Dom; eapply byteFacts_same_array with (l:=l); [reflexivity|eapply byteFacts_frame;
      [exact (table_bytes State a Dom)|exact (global_rest_bytes Safe a Dom)|exact F]].
  - intros a Dom; eapply wordFacts_same_array with (l:=l); [reflexivity|eapply wordFacts_frame;
      [exact (table_words State a Dom)|exact (global_rest_words Safe a Dom)|exact F]].
  - intros h H; destruct (Nat.eq_dec h g) as [Eq|Other].
    + subst h; pose proof (global_result_read Result) as Read; rewrite (table_projection State) in Read; exact Read.
    + rewrite (descriptor_read_frame F (global_rest_globals Safe H Other)); cbn [AguaL.setHeap AguaL.heap AguaL.setGlobal AguaL.globals].
      rewrite (proj2 (Nat.eqb_neq h g) Other); exact (table_globals State H).
  - exact (table_rom_fit State).
  - rewrite (descriptor_frame _ F); eapply bytes_frame; [exact F|exact (global_rest_rom Safe)|exact (table_rom_data State)].
Qed.
Print Assumptions table_global_update.
End AguaLTableGlobalUpdate.
