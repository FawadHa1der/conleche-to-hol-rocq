(** Binary size witnesses avoid evaluating the 2^32-element arrays.
    Recover each pointer, size and array read from the physical relation
    at the state where it is used, including reads after insertion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush X64NanonPushFrame AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush X64NanonPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonPushReads.

Local Opaque checkerTable presized load abiSz abiWords Nat.pow.

Definition recorded input pins :=
  AguaL.set64 (presized input pins) (AguaL.tier0 33) (W 0) (W 0).
Definition tagged input pins :=
  AguaL.set64 (recorded input pins) (AguaL.tier0 34) (W 16) (W 1).
Definition filled input pins :=
  AguaL.set64 (tagged input pins) (AguaL.tier0 34) (W 17) (W 0).

Lemma word_size input pins a :
  Z.of_nat (List.length (AguaL.words (presized input pins) (AguaL.tier0 a))) =
  abiSizeZ checkerTable (AguaL.tier0 a).
Proof.
  rewrite (header_sizes (presized_frame input pins) (AguaL.tier0 a)).
  change (Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable (AguaL.tier0 a)))) =
          abiSizeZ checkerTable (AguaL.tier0 a)).
  rewrite repeat_length, abi_size_binary. reflexivity.
Qed.

Lemma old_sizes input pins :
  Z.of_nat (List.length (AguaL.words (presized input pins) (AguaL.tier0 1))) = 256 /\
  Z.of_nat (List.length (AguaL.words (presized input pins) (AguaL.tier0 33))) = 4294967296 /\
  Z.of_nat (List.length (AguaL.words (presized input pins) (AguaL.tier0 34))) = 4294967296.
Proof.
  rewrite !word_size. exact (conj (proj2 nanon_sizes) (conj nanon_record_size (proj1 nanon_sizes))).
Qed.

Lemma count_addr G d r : LayoutOk G -> layoutTable G = checkerTable ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d r = W 34 ->
  addr d (Addr R15 (Some (r,Sc8)) 43072) = cell G 1 34.
Proof.
  intros Layout Table Base Index. destruct control_slot as [Dom Off].
  rewrite <- Table in Dom, Off.
  change (W (U (regs d R15) + 43072 + 8 * U (regs d r)) = cell G 1 34).
  rewrite Base, Index. change (U (W 34)) with 34.
  unfold cell, headerBase. rewrite address_offset, (@layout_relative G Layout _ _ Dom Off).
  unfold address. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. now f_equal.
Qed.

Lemma record_addr G d :
  regs d RCX = headerBase G 33 -> regs d RAX = W 0 ->
  addr d (Addr RCX (Some (RAX,Sc8)) 0) = cell G 33 0.
Proof.
  intros Base Index. change (W (U (regs d RCX) + 0 + 8 * U (regs d RAX)) = cell G 33 0).
  rewrite Base, Index. change (U (W 0)) with 0.
  unfold cell, offset. now rewrite Z.add_0_r.
Qed.

Lemma slot_addr G d r x i :
  regs d r = headerBase G 34 -> regs d x = address i -> Z.of_nat i < wordModulus ->
  addr d (Addr r (Some (x,Sc8)) 0) = cell G 34 i.
Proof.
  intros Base Index Bound.
  change (W (U (regs d r) + 0 + 8 * U (regs d x)) = cell G 34 i).
  rewrite Base, Index, (@address_value i Bound).
  unfold cell, offset. rewrite Nat2Z.inj_mul, Z.add_0_r. reflexivity.
Qed.

Lemma counter_length b G input pins origin n d :
  Live b G (presized input pins) origin n d ->
  load 8 (dmem d) (addr d (slot R15 2936)) = Some (U (W 256)).
Proof.
  intros [_ Tab _ M _ _ _ Base Tier _ _ _ _ _ _].
  pose proof (proj1 control_slot) as Dom. pose proof control_len as Len.
  rewrite <- Tab in Dom, Len.
  change (load 8 (dmem d) (descriptor d 2936) = Some (U (W 256))).
  rewrite (@descriptor_table_cell G d 2936 Base), <- Len.
  rewrite <- (proj1 (old_sizes input pins)), (mem_size64 M _ Dom).
  exact (mem_length M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Lemma counter_value b G input pins origin n d :
  Live b G (presized input pins) origin n d -> regs d RAX = W 34 ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RAX,Sc8)) 43072)) = Some (U (W 0)).
Proof.
  intros [L Tab _ M _ _ _ Base _ _ _ _ _ _ _] Index.
  rewrite (count_addr G d RAX L Tab Base Index).
  exact (probe_read G (presized input pins) d 1 34 M
    (touched_dom G 1 Tab (or_intror (or_intror eq_refl)))
    (probe_checked _ 1 34 ltac:(unfold wordModulus; lia) (nanon_count input pins))).
Qed.

Lemma record_length b G input pins origin n d :
  Live b G (presized input pins) origin n d ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RSI,Sc8)) 2000)) = Some (U (W 4294967296)).
Proof.
  intros [_ Tab _ M _ _ _ Base Tier _ _ _ _ _ _].
  destruct (record_slot G Tab) as [Dom Len _].
  rewrite (probe_descriptor G d 2000 Base Tier), <- Len,
    <- (proj1 (proj2 (old_sizes input pins))), (mem_size64 M _ Dom).
  exact (mem_length M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Lemma slot_length b G m origin n d :
  Live b G m origin n d ->
  Z.of_nat (List.length (AguaL.words m (AguaL.tier0 34))) = 4294967296 ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RSI,Sc8)) 2016)) = Some (U (W 4294967296)).
Proof.
  intros [_ Tab _ M _ _ _ Base Tier _ _ _ _ _ _] Length.
  destruct (probe_slot G Tab) as [Dom Len _].
  rewrite (probe_descriptor G d 2016 Base Tier), <- Len, <- Length, (mem_size64 M _ Dom).
  exact (mem_length M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Lemma record_pointer b G m origin n d :
  Live b G m origin n d ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RSI,Sc8)) 536)) = Some (U (headerBase G 33)).
Proof.
  intros [_ Tab _ M _ _ _ Base Tier _ _ _ _ _ _].
  destruct (record_slot G Tab) as [Dom _ Pos].
  rewrite (probe_descriptor G d 536 Base Tier), <- Pos.
  exact (mem_base M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Lemma slot_pointer b G m origin n d :
  Live b G m origin n d ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RSI,Sc8)) 552)) = Some (U (headerBase G 34)).
Proof.
  intros [_ Tab _ M _ _ _ Base Tier _ _ _ _ _ _]. exact (probe_base G m d Tab M Base Tier).
Qed.

Lemma slot_header b G input pins origin n d :
  Live b G (presized input pins) origin n d -> regs d RAX = headerBase G 34 ->
  load 8 (dmem d) (addr d (slot RAX 0)) = Some (U (W 0)).
Proof.
  intros [_ Tab _ M _ _ _ _ _ _ _ _ _ _ _] Base.
  change (load 8 (dmem d) (W (U (regs d RAX) + 0 + 0)) = Some (U (W 0))).
  rewrite Base, Z.add_0_r.
  exact (probe_read G _ d 34 0 M (slot_dom _ _ _ _ (probe_slot G Tab))
    (cells_capacity _ (probe_cells input pins))).
Qed.

Lemma slot_offset b G input pins origin n d :
  Live b G (recorded input pins) origin n d -> regs d RAX = headerBase G 34 ->
  load 8 (dmem d) (addr d (slot RAX 8)) = Some (U (W 0)).
Proof.
  intros [_ Tab _ M _ _ _ _ _ _ _ _ _ _ _] Base.
  change (load 8 (dmem d) (W (U (regs d RAX) + 8 + 0)) = Some (U (W 0))).
  rewrite Base, Z.add_0_r.
  exact (probe_read G _ d 34 1 M (slot_dom _ _ _ _ (probe_slot G Tab))
    (probe_checked (recorded input pins) 34 1 ltac:(unfold wordModulus; lia)
      (proj1 (nanon_record_reads input pins)))).
Qed.

(* Keep the frame argument abstract while reducing the tier comparison.
   Specializing first can normalize the presized vectors during conversion. *)
Local Lemma record_cells m : ProbeCells m ->
  ProbeCells (AguaL.set64 m (AguaL.tier0 33) (W 0) (W 0)).
Proof.
  intros [Cap Off Gen Old]. constructor; [exact Cap|exact Off|exact Gen|exact Old].
Qed.

Lemma generation b G input pins origin n d :
  Live b G (recorded input pins) origin n d ->
  load 8 (dmem d) (addr d (slot R15 43568)) = Some (U (W 0)).
Proof.
  intros [L Tab _ M _ _ _ Base _ _ _ _ _ _ _].
  apply (probe_generation G (recorded input pins) d L Tab M Base).
  exact (record_cells _ (probe_cells input pins)).
Qed.

End X64NanonPushReads.
