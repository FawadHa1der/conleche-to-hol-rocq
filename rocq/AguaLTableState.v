(** Shared finite-domain state representation for the actual descriptor
    table. Undeclared arrays/globals require no memory cell. The complete ROM
    is represented once; expression-specific observations are derived. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLCompileExpr AguaLCompileContext
  AguaLArrayMemory AguaLHeapView AguaLTable AguaLTableFacts AguaLCompilerWF AguaLRomTable.
Import ListNotations X64Words X64 X64Frames AguaLCompileExpr AguaLCompileContext
  AguaLArrayMemory AguaLHeapView AguaLTable AguaLTableFacts AguaLCompilerWF AguaLRomTable.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLTableState.
Record TableState c t w l d : Prop := {
  table_projection : tab c=projectTable t;
  table_bytes : forall a,dom8 t a=true -> ByteFacts (exprContext c) w l d a;
  table_words : forall a,dom64 t a=true -> WordFacts (exprContext c) w l d a;
  table_globals : forall g,(g<ng t)%nat ->
    load 8 (dmem d) (descriptor d (globOff t g))=Some (U (AguaL.globals (AguaL.heap l) g));
  table_rom_fit : Z.of_nat (List.length (AguaLTable.rom t))<wordModulus;
  table_rom_data : BytesAt (dmem d) (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t))
}.
Record TableSafe c t w l d A : Prop := {
  safe_table_bytes : forall a,dom8 t a=true -> ByteSafe (exprContext c) w l d a A;
  safe_table_words : forall a,dom64 t a=true -> WordSafe (exprContext c) w l d a A;
  safe_table_globals : forall g,(g<ng t)%nat -> wordSafe A (descriptor d (globOff t g));
  safe_table_rom : bytesSafe A (AguaLTable.rom t) (descriptor d (AguaLTable.romBase t))
}.
Theorem table_literal c t w l d xs : TableState c t w l d -> romContains t xs=true -> RomFacts (exprContext c) d xs.
Proof. intros State InRom; eapply table_rom_facts; [exact (table_projection State)|exact (table_rom_fit State)|exact (table_rom_data State)|exact InRom]. Qed.
Theorem table_source c t w l d s : TableState c t w l d -> byteSourceWF t s=true -> SourceFacts (exprContext c) w l d s.
Proof.
  intros State WF; destruct s; cbn [SourceFacts byteSourceWF] in *; [apply (table_bytes State),WF|].
  apply andb_true_iff in WF; apply table_literal with (t:=t) (w:=w) (l:=l); [exact State|exact (proj1 WF)].
Qed.
Theorem table_source_safe c t w l d s A : tab c=projectTable t -> TableSafe c t w l d A ->
  byteSourceWF t s=true -> SourceSafe (exprContext c) w l d s A.
Proof.
  intros Table Safe WF; destruct s; cbn [SourceSafe byteSourceWF] in *; [apply (safe_table_bytes Safe),WF|].
  apply andb_true_iff in WF; eapply table_rom_safe; [exact Table|exact (safe_table_rom Safe)|exact (proj1 WF)].
Qed.
Theorem table_state_frame c t w l d u A : TableState c t w l d -> TableSafe c t w l d A ->
  Frame A d u -> TableState c t w l u.
Proof.
  intros State Safe F; constructor.
  - exact (table_projection State).
  - intros a Dom; eapply byteFacts_frame; [exact (table_bytes State a Dom)|exact (safe_table_bytes Safe a Dom)|exact F].
  - intros a Dom; eapply wordFacts_frame; [exact (table_words State a Dom)|exact (safe_table_words Safe a Dom)|exact F].
  - intros g Bound; rewrite (descriptor_read_frame F (safe_table_globals Safe Bound)); exact (table_globals State Bound).
  - exact (table_rom_fit State).
  - rewrite (descriptor_frame _ F); eapply bytes_frame; [exact F|exact (safe_table_rom Safe)|exact (table_rom_data State)].
Qed.
Print Assumptions table_source.
Print Assumptions table_state_frame.
End AguaLTableState.
