(** At the actual scan index, derive both MOVZX reads from the current
    byte array and the descriptor table's ROM. In particular the
    two character classes are not assumptions of the execution proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PinReads X64RomNameHead
  X64RomNameTag X64RomParentFrame X64RomParentSteps X64RomScanSource
  AguaL AguaLTable AguaLAbiInitialHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLCheckLoadedNanonPush AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Memory X64PinReads X64RomNameHead
  X64RomNameTag X64RomParentFrame X64RomParentSteps X64RomScanSource
  AguaLTable AguaLAbiInitialHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomScanReads.

Lemma class_disp : romBase checkerTable + Z.of_nat 631 = 5039.
Proof. reflexivity. Qed.
Lemma class_slice : firstn 256 (skipn 631 (rom checkerTable)) = AguaCheckerInlinedData0009.
Proof. reflexivity. Qed.
Lemma class_size : List.length AguaCheckerInlinedData0009 = 256%nat.
Proof. reflexivity. Qed.

Definition zeroClass ch :=
  nth_error AguaCheckerInlinedData0009 (Z.to_nat (UB ch)) = Some (B 0).
Lemma class_E : zeroClass (B 69).
Proof. reflexivity. Qed.
Lemma class_q : zeroClass (B 113).
Proof. reflexivity. Qed.

Local Opaque load checkerTable AguaCheckerInlinedData0001 AguaCheckerInlinedData0009 nanonPushed.

Lemma zero_class_rom ch : zeroClass ch ->
  nth_error (rom checkerTable) (631+Z.to_nat (UB ch)) = Some (B 0).
Proof.
  intro Zero. rewrite <- nth_error_skipn.
  rewrite <- (firstn_skipn 256 (skipn 631 (rom checkerTable))), class_slice.
  rewrite nth_error_app1; [exact Zero|]. rewrite class_size.
  pose proof (UB_range ch). lia.
Qed.

Lemma class_read {G m d ch} :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  regs d RDX = W (UB ch) -> zeroClass ch ->
  load 1 (dmem d) (addr d (Addr R15 (Some (RDX,Sc1)) 5039)) = Some (UB (B 0)).
Proof.
  intros Table M Reg Index Zero.
  assert (At : addr d (Addr R15 (Some (RDX,Sc1)) 5039) =
               address (romStart G + (631 + Z.to_nat (UB ch)))).
  { rewrite <- address_offset, <- rom_cell.
    change (W (U (regs d R15) + 5039 + 1 * U (regs d RDX)) =
            W (U (W (Z.of_nat (tableAddress G) + romBase (layoutTable G))) +
               Z.of_nat (631 + Z.to_nat (UB ch)))).
    assert (Idx : U (regs d RDX) = Z.of_nat (Z.to_nat (UB ch))).
    { rewrite Index, U_W, Z2Nat.id by (pose proof (UB_range ch); lia).
      apply Z.mod_small. pose proof (UB_range ch). unfold wordModulus. lia. }
    rewrite U_W, W_add_mod, Reg, Idx, Table, Z.mul_1_l, Nat2Z.inj_add, <- class_disp.
    f_equal. now rewrite !Z.add_assoc. }
  rewrite At. apply load_single. apply (mem_rom M). rewrite Table.
  exact (zero_class_rom ch Zero).
Qed.

Lemma pin_chars input pins extra : pins = AguaCheckerInlinedData0001 ++ extra ->
  tagAt (nanonPushed input pins) (W 10) = Some (B 69) /\
  tagAt (nanonPushed input pins) (W 11) = Some (B 113).
Proof.
  intro Match. unfold tagAt. rewrite pushed_bytes, Match.
  destruct scan_pin_prefix as [rest Prefix]. rewrite Prefix. split; reflexivity.
Qed.

Definition savedChar d ch := setReg d RDX (W (UB ch)).
Record CharReads d ch : Prop := {
  char_byte : load 1 (dmem d) (addr d (Addr RCX (Some (RAX,Sc1)) 0)) = Some (UB ch);
  char_zero : load 1 (dmem (savedChar d ch))
    (addr (savedChar d ch) (Addr R15 (Some (RDX,Sc1)) 5039)) = Some (UB (B 0))
}.

Lemma char_reads {b G input pins origin d} i ch :
  layoutTable G = checkerTable -> ParentFrame b G input pins origin d ->
  regs d RCX = pinBase G -> regs d RAX = i ->
  tagAt (nanonPushed input pins) i = Some ch -> zeroClass ch -> CharReads d ch.
Proof.
  intros Table F Base Index Byte Zero.
  pose proof (pf_memory _ _ _ _ _ _ F) as M. constructor.
  - exact (reader_tag_address G (nanonPushed input pins) d i ch Table M Base Index Byte).
  - exact (@class_read G (nanonPushed input pins) (savedChar d ch) ch Table M
      (pf_table _ _ _ _ _ _ F) eq_refl Zero).
Qed.

End X64RomScanReads.
