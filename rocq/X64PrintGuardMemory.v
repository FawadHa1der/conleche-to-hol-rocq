(** Strengthen the original guard with a memory postcondition so
    the output calls can read the rest of the image. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64DecodeRM X64DecodeChecker X64ELFMainCall X64MainMoves X64MainTail
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64DecodeRM X64DecodeChecker X64ELFMainCall X64MainMoves X64MainTail
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64PrintGuard.
Import X64PrintGuard.
Module X64PrintGuardMemory.

Local Opaque W U sub add store offset numericExecute choose.

Theorem print_guard_memory bias sp d bits :
  0 <= bias -> 2642696 + bias <= Z.of_nat sp ->
  Z.of_nat (sp+384) < wordModulus ->
  regs d RSP = address (sp+384) ->
  Saves (dmem d) sp -> BytesAt (dmem d) (printPC bias) guard ->
  exists out, drive numericExecute 5 (State d (printPC bias)) bits =
    Some (State out (destination bias (regs d RDI) (regs d RSI)),skip (skip bits)) /\
    regs out RDI = regs d RDI /\ regs out RSI = regs d RSI /\
    regs out RSP = address (sp+376) /\ dmem out = dmem (saved d).
Proof.
  intros Low Image Top Stack Save Code.
  assert (Read : exists v, load 8 (dmem d) (sub (regs d RSP) (W 8)) = Some v).
  { rewrite (saved_address sp d Stack). apply load_owned. intros i I. rewrite address_offset.
    apply Save. lia. }
  pose proof (guard_loaded bias sp d Low Image Top Stack Code) as Loaded.
  unfold guard in Code,Loaded.
  destruct (bytes_split _ _ _ _ Code) as [Push _].
  destruct (bytes_split _ _ _ _ Loaded) as [_ Rest].
  destruct (bytes_split _ _ _ _ Rest) as [Immediate Rest1].
  destruct (bytes_split _ _ _ _ Rest1) as [First Rest2].
  destruct (bytes_split _ _ _ _ Rest2) as [Second Branch].
  cbn [saveRax acceptImm xorFirst orSecond List.length] in Immediate, First, Second, Branch.
  set (a := setReg (saved d) RAX acceptWord).
  set (x := logic a (xorWord (regs a RAX) (regs a RDI)) (bits 0%nat)).
  set (y := logic x (orWord (regs x RAX) (regs x RSI)) (skip bits 0%nat)).
  pose proof (saved_step _ d bits Push Read) as Start.
  pose proof (immediate_step _ (saved d) bits Immediate) as Const.
  (* Transport only the memory projection. This keeps conversion away
     from the concrete instruction addresses and the saved word. *)
  assert (MA : dmem a = dmem (saved d)) by reflexivity.
  assert (MX : dmem x = dmem a) by reflexivity.
  assert (MY : dmem y = dmem x) by reflexivity.
  rewrite <- MA in First, Second, Branch.
  rewrite <- MX in Second, Branch. rewrite <- MY in Branch.
  pose proof (xor_step _ a bits First) as Mix.
  pose proof (or_step _ x (skip bits) Second) as Compare.
  pose proof (branch_step _ y (skip (skip bits)) Branch) as Last.
  assert (Flag : zf (status y) = accepted (regs d RDI) (regs d RSI)).
  { exact (guard_equal (regs d RDI) (regs d RSI)). }
  rewrite Flag, !offset_add in Last.
  change (choose (numericExecute (State y (offset (printPC bias) 17))) (skip (skip bits)) =
    Some (State y (if accepted (regs d RDI) (regs d RSI)
      then add (offset (printPC bias) 19) (W 36) else offset (printPC bias) 19),skip (skip bits))) in Last.
  rewrite (proj2 (guard_pc bias)), (proj1 (guard_pc bias)) in Last.
  exists y. split.
  - cbn [drive]. rewrite Start, Const. fold a. rewrite Mix. fold x. rewrite Compare. fold y.
    rewrite !offset_add. cbn [Nat.add]. rewrite Last. reflexivity.
  - split; [reflexivity|]. split; [reflexivity|].
    split; [exact (saved_address sp d Stack)|reflexivity].
Qed.

End X64PrintGuardMemory.
Print Assumptions X64PrintGuardMemory.print_guard_memory.
