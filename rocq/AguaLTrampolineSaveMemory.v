(** The save prefix's four byte stores establish the actual table-saved
    words and preserve every byte outside their 32-byte area. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64StoreValues
  AguaLCompilerLeaf AguaLCompileProgram AguaLTrampolineSave AguaLTrampolineSaved AguaLPhysicalLayout AguaLPhysicalMemory AguaLEntryArgumentLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64StoreValues
  AguaLCompilerLeaf AguaLCompileProgram AguaLTrampolineSave AguaLTrampolineSaved AguaLPhysicalLayout AguaLPhysicalMemory AguaLEntryArgumentLayout.
Set Implicit Arguments.
Module AguaLTrampolineSaveMemory.
Definition quadMemory m a v0 v1 v2 v3 :=
  store 8 (store 8 (store 8 (store 8 m (offset a (8*0)) (U v0)) (offset a (8*1)) (U v1))
    (offset a (8*2)) (U v2)) (offset a (8*3)) (U v3).
Lemma quad_values m base v0 v1 v2 v3 : WordsAt (quadMemory m (address base) v0 v1 v2 v3) base [v0;v1;v2;v3].
Proof.
  intros j J; change (j<4)%nat in J; rewrite <-address_offset.
  destruct j as [|[|[|[|j]]]]; try lia; unfold quadMemory; cbn [nth].
  all: repeat first [rewrite store_preserves_other_array_word by (unfold wordModulus; lia)|rewrite load_store_word]; reflexivity.
Qed.
Lemma quad_outside m a v0 v1 v2 v3 q : ~region a 32 q -> quadMemory m a v0 v1 v2 v3 q=m q.
Proof.
  intro Outside; unfold quadMemory.
  rewrite !store_word_frame; [reflexivity| | | |]; intros b B Eq; apply Outside;
    [exists (8*0+b)%nat|exists (8*1+b)%nat|exists (8*2+b)%nat|exists (8*3+b)%nat];
    split; try lia; rewrite <-offset_add; exact Eq.
Qed.
Lemma save_address G np d j : np=entryArguments G -> U (regs d RDI)=Z.of_nat (tableAddress G) ->
  addr d (slot RDI (saveOffset (layoutTable G) np+8*Z.of_nat j))=offset (address (tableEnd G)) (8*j).
Proof.
  intros Count Table; rewrite address_offset; unfold addr,slot; cbn [base index displacement]; rewrite Table,Z.add_0_r.
  unfold address; rewrite Nat2Z.inj_add,Nat2Z.inj_mul; pose proof (@save_table_end G np Count); cbn [Z.of_nat]; f_equal; lia.
Qed.
Theorem save_memory G np d : np=entryArguments G -> U (regs d RDI)=Z.of_nat (tableAddress G) ->
  dmem (saveState (layoutTable G) np d)=quadMemory (dmem d) (address (tableEnd G)) (regs d R15) (regs d RBX) (regs d R12) (regs d R13).
Proof.
  intros Count Table.
  assert (A0:addr d (slot RDI (saveOffset (layoutTable G) np))=offset (address (tableEnd G)) (8*0)).
  { pose proof (@save_address G np d 0 Count Table) as H; cbn [Z.of_nat] in H; rewrite Z.mul_0_r,Z.add_0_r in H; exact H. }
  pose proof (@save_address G np d 1 Count Table) as A1.
  pose proof (@save_address G np d 2 Count Table) as A2.
  pose proof (@save_address G np d 3 Count Table) as A3.
  change (store 8 (store 8 (store 8 (store 8 (dmem d) (addr d (slot RDI (saveOffset (layoutTable G) np))) (U (regs d R15)))
    (addr d (slot RDI (saveOffset (layoutTable G) np+8))) (U (regs d RBX)))
    (addr d (slot RDI (saveOffset (layoutTable G) np+16))) (U (regs d R12)))
    (addr d (slot RDI (saveOffset (layoutTable G) np+24))) (U (regs d R13))=quadMemory (dmem d) (address (tableEnd G)) (regs d R15) (regs d RBX) (regs d R12) (regs d R13)).
  unfold quadMemory; rewrite A0.
  change (8*Z.of_nat 1)%Z with 8%Z in A1; change (8*Z.of_nat 2)%Z with 16%Z in A2; change (8*Z.of_nat 3)%Z with 24%Z in A3.
  rewrite A1,A2,A3; reflexivity.
Qed.
Theorem save_table_values G np d : np=entryArguments G -> U (regs d RDI)=Z.of_nat (tableAddress G) ->
  WordsAt (dmem (saveState (layoutTable G) np d)) (tableEnd G) (tableSaves d).
Proof. intros Count Table; rewrite save_memory by assumption; apply quad_values. Qed.
Print Assumptions save_table_values.
End AguaLTrampolineSaveMemory.
