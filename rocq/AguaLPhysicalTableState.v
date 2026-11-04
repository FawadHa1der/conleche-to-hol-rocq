(** The upstream physical MemRel supplies the finite TableState and the
    nonwrapping AddressLayout used by all checked expression/data commands. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLArrayMemory AguaLHeapView AguaLTable AguaLTableFacts AguaLTableState AguaLAddressLayout AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLArrayMemory AguaLHeapView AguaLTable AguaLTableFacts AguaLTableState AguaLAddressLayout AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPhysicalTableState.
Definition layoutWorld G := World (fun a=>address (arrayAddress G (pos8 (layoutTable G) a)))
  (fun a=>if dom64 (layoutTable G) a then address (arrayAddress G (pos64 (layoutTable G) a))
    else match tbl64 (layoutTable G) a with Some off=>tableCell G (Z.of_nat off)|None=>address (arrayAddress G (pos64 (layoutTable G) a)) end).
Lemma declared_word_base G a : dom64 (layoutTable G) a=true ->
  wordBase (layoutWorld G) a=address (arrayAddress G (pos64 (layoutTable G) a)).
Proof. intro Dom; cbn [layoutWorld wordBase]; now rewrite Dom. Qed.
Lemma descriptor_table_cell G d off : U (regs d R15)=Z.of_nat (tableAddress G) -> descriptor d off=tableCell G off.
Proof. intro T; unfold descriptor,addr,slot,tableCell; cbn [base index displacement]; rewrite T; f_equal; ring. Qed.
Lemma rom_cell G : tableCell G (romBase (layoutTable G))=address (romStart G).
Proof. unfold tableCell,address,romStart,romBase; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; f_equal; cbn [Z.of_nat]; ring. Qed.
Theorem physical_bytes G c l d a : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> dom8 (layoutTable G) a=true ->
  ByteFacts (exprContext c) (layoutWorld G) l d a.
Proof.
  intros L M T R Dom; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
  pose proof (@layout_byte_end G (pos8 (layoutTable G) a) L P) as End.
  pose proof (mem_size8 M a Dom) as Size; constructor.
  - rewrite Size; lia.
  - change (load 8 (dmem d) (descriptor d (tByteLength (tab c) a))=Some (Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)))).
    rewrite T; change (load 8 (dmem d) (descriptor d (len8 (layoutTable G) a))=Some (Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)))).
    rewrite (@descriptor_table_cell G d) by exact R; unfold len8; rewrite (mem_length M (p:=pos8 (layoutTable G) a) ltac:(lia)),address_value by lia; now rewrite Size.
  - change (load 8 (dmem d) (descriptor d (tByteBase (tab c) a))=Some (U (address (arrayAddress G (pos8 (layoutTable G) a))))).
    rewrite T; rewrite (@descriptor_table_cell G d) by exact R; apply (mem_base M); lia.
  - intros i value At; cbn [layoutWorld byteBase]; rewrite address_offset; apply (mem_get8 M a Dom i At).
Qed.
Theorem physical_words G c l d a : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> dom64 (layoutTable G) a=true ->
  WordFacts (exprContext c) (layoutWorld G) l d a.
Proof.
  intros L M T R Dom; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B].
  pose proof (@layout_word_end G (pos64 (layoutTable G) a) L P B) as End.
  pose proof (mem_size64 M a Dom) as Size; constructor.
  - rewrite Size; lia.
  - change (load 8 (dmem d) (descriptor d (tWordLength (tab c) a))=Some (Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)))).
    rewrite T; change (load 8 (dmem d) (descriptor d (len64 (layoutTable G) a))=Some (Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)))).
    rewrite (@descriptor_table_cell G d) by exact R; unfold len64; rewrite (mem_length M B),address_value by lia; now rewrite Size.
  - change (load 8 (dmem d) (descriptor d (tHalfLength (tab c) a))=Some (2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)))).
    rewrite T; change (load 8 (dmem d) (descriptor d (len32 (layoutTable G) a))=Some (2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)))).
    rewrite (@descriptor_table_cell G d) by exact R; unfold len32; rewrite (mem_halves M P B),address_value by (rewrite Nat2Z.inj_mul; lia).
    rewrite Nat2Z.inj_mul,Size; reflexivity.
  - rewrite declared_word_base by exact Dom; change (load 8 (dmem d) (descriptor d (tWordBase (tab c) a))=Some (U (address (arrayAddress G (pos64 (layoutTable G) a))))).
    rewrite T; rewrite (@descriptor_table_cell G d) by exact R; exact (mem_base M B).
  - intros i value At; rewrite declared_word_base by exact Dom; rewrite address_offset; apply (mem_get64 M a Dom i At).
Qed.
Theorem physical_table_state G c l d : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  TableState c (layoutTable G) (layoutWorld G) l d.
Proof.
  intros L M T R; constructor.
  - exact T.
  - intros a Dom; apply physical_bytes; assumption.
  - intros a Dom; apply physical_words; assumption.
  - intros g Bound; rewrite (@descriptor_table_cell G d) by exact R; unfold tableCell; rewrite <-global_offset; exact (mem_global M Bound).
  - pose proof (rom_layout_end L); lia.
  - rewrite (@descriptor_table_cell G d) by exact R; rewrite rom_cell; intros i value At; rewrite address_offset; exact (mem_rom M i At).
Qed.
Theorem physical_address_layout G l d : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> AddressLayout (layoutTable G) (layoutWorld G) l d.
Proof.
  intros L M R; constructor.
  - intros a Dom; pose proof (@layout_byte_end G (pos8 (layoutTable G) a) L (@table_pos8_bounds (layoutTable G) a Dom)) as End.
    cbn [layoutWorld byteBase]; rewrite (mem_size8 M a Dom),address_value by lia; exact End.
  - intros a Dom; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B]; pose proof (@layout_word_end G (pos64 (layoutTable G) a) L P B) as End.
    rewrite declared_word_base by exact Dom; rewrite (mem_size64 M a Dom),address_value by lia; exact End.
  - rewrite (@descriptor_table_cell G d) by exact R; rewrite rom_cell; pose proof (rom_layout_end L) as End; rewrite address_value by lia; exact End.
Qed.
Print Assumptions physical_table_state.
Print Assumptions physical_address_layout.
End AguaLPhysicalTableState.
