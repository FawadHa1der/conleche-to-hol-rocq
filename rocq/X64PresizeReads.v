(** The three presize_tables blocks use a scaled, zero tier index to
    select an array length and base. The accepted gate justifies reading
    word zero, independently of the contents left by earlier blocks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PresizeFrame
  AguaL AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLHeapView
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiInitialHeap AguaLConsPresize AguaLPresizeWords AguaCheckerTable.
Import X64Words X64 X64Memory X64PresizeFrame AguaLTable AguaLTableFacts
  AguaLCompilerLeaf AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLAbiInitialHeap AguaLConsPresize AguaLPresizeWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeReads.

Record PresizeSlot G (a : nat) (len base : Z) : Prop := {
  slot_dom : dom64 (layoutTable G) (AguaL.tier0 a) = true;
  slot_len : AguaLTable.len64 (layoutTable G) (AguaL.tier0 a) = len;
  slot_base : base64 (layoutTable G) (AguaL.tier0 a) = base
}.
Definition headerBase G a :=
  address (arrayAddress G (pos64 (layoutTable G) (AguaL.tier0 a))).

Lemma presize_positions :
  pos64 checkerTable (AguaL.tier0 5) = 10%nat /\
  pos64 checkerTable (AguaL.tier0 28) = 55%nat /\
  pos64 checkerTable (AguaL.tier0 30) = 59%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma app_slot G : layoutTable G = checkerTable -> PresizeSlot G 5 1560 96.
Proof. intro Table. constructor; rewrite Table; vm_compute; reflexivity. Qed.
Lemma lam_slot G : layoutTable G = checkerTable -> PresizeSlot G 28 1920 456.
Proof. intro Table. constructor; rewrite Table; vm_compute; reflexivity. Qed.
Lemma forall_slot G : layoutTable G = checkerTable -> PresizeSlot G 30 1952 488.
Proof. intro Table. constructor; rewrite Table; vm_compute; reflexivity. Qed.

Local Opaque checkerTable.

(** Later blocks reload the input length from the updated heap. *)
Lemma presize_input_any G m d :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem d) (addr d (slot R15 1480)) = Some (U (AguaL.len8 m 243)).
Proof.
  intros Table M Reg. destruct input_location as [Dom Len]. rewrite <- Table in Dom, Len.
  change (load 8 (dmem d) (descriptor d 1480) = Some (U (AguaL.len8 m inputArray))).
  rewrite (@descriptor_table_cell G d 1480 Reg), <- Len.
  unfold AguaL.len8. rewrite (mem_size8 M inputArray Dom). apply (mem_length M).
  pose proof (@table_pos8_bounds _ _ Dom). lia.
Qed.

Lemma presize_descriptor G d off :
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RCX = W 0 ->
  addr d (Addr R15 (Some (RCX,Sc8)) off) = tableCell G off.
Proof.
  intros Table Zero.
  change (W (U (regs d R15) + off + 8 * U (regs d RCX)) =
          W (Z.of_nat (tableAddress G) + off)).
  rewrite Table, Zero, presize_zero_unsigned, Z.mul_0_r, Z.add_0_r. reflexivity.
Qed.

Lemma presize_length G m d a len base :
  MemRel G m (dmem d) -> PresizeSlot G a len base ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RCX = W 0 ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RCX,Sc8)) len)) =
    Some (U (AguaL.len64 m (AguaL.tier0 a))).
Proof.
  intros M [Dom Len _] Table Zero.
  rewrite (presize_descriptor G d len Table Zero), <- Len.
  unfold AguaL.len64. rewrite (mem_size64 M _ Dom).
  exact (mem_length M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Lemma presize_base G m d a len base :
  MemRel G m (dmem d) -> PresizeSlot G a len base ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d RCX = W 0 ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RCX,Sc8)) base)) =
    Some (U (headerBase G a)).
Proof.
  intros M [Dom _ Base] Table Zero.
  rewrite (presize_descriptor G d base Table Zero), <- Base.
  exact (mem_base M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

(** The final comparison with the descriptor uses the machine word,
    so prove this bound directly on the observed length. *)
Local Opaque U W X64CompilerBin.X64CompilerBin.evalBin AguaL.len64.
Lemma presize_positive m a n :
  presizeGate m a n = true -> 0 < U (AguaL.len64 m (AguaL.tier0 a)).
Proof.
  unfold presizeGate. rewrite !andb_true_iff. intros [_ [Low [High Room]]].
  cbn [AguaL.evalCmp] in Low, High, Room.
  apply Z.leb_le in Low. apply Z.leb_le in High. apply Z.leb_le in Room.
  rewrite presize_eight_unsigned in Low. rewrite presize_limit_unsigned in High.
  rewrite presize_twice in Room by exact High. lia.
Qed.

Local Transparent U W X64CompilerBin.X64CompilerBin.evalBin AguaL.len64.
Lemma presize_nonempty m a n :
  presizeGate m a n = true -> (0 < List.length (AguaL.words m (AguaL.tier0 a)))%nat.
Proof.
  intro Gate. pose proof (presize_positive m a n Gate) as Positive.
  unfold AguaL.len64 in Positive.
  destruct (AguaL.words m (AguaL.tier0 a)) as [|x xs].
  - change (0 < 0) in Positive. lia.
  - cbn [List.length]. lia.
Qed.

Lemma presize_header G m d a len base n :
  MemRel G m (dmem d) -> PresizeSlot G a len base -> presizeGate m a n = true ->
  load 8 (dmem d) (headerBase G a) =
    Some (U (AguaL.getD (W 0) (AguaL.words m (AguaL.tier0 a)) 0)).
Proof.
  intros M [Dom _ _] Gate. pose proof (presize_nonempty m a n Gate) as Positive.
  assert (First : nth_error (AguaL.words m (AguaL.tier0 a)) 0 =
    Some (AguaL.getD (W 0) (AguaL.words m (AguaL.tier0 a)) 0)).
  { destruct (AguaL.words m (AguaL.tier0 a)); [cbn [List.length] in Positive; lia|reflexivity]. }
  pose proof (mem_get64 M (AguaL.tier0 a) Dom 0 First) as Read.
  rewrite Nat.mul_0_r, Nat.add_0_r in Read. exact Read.
Qed.

Lemma presize_read_header G m d a len base n :
  MemRel G m (dmem d) -> PresizeSlot G a len base -> presizeGate m a n = true ->
  regs d RAX = headerBase G a ->
  load 8 (dmem d) (addr d (slot RAX 0)) =
    Some (U (AguaL.getD (W 0) (AguaL.words m (AguaL.tier0 a)) 0)).
Proof.
  intros M Slot Gate Reg.
  assert (At : addr d (slot RAX 0) = headerBase G a).
  { change (W (U (regs d RAX) + 0 + 0) = headerBase G a).
    now rewrite !Z.add_0_r, W_U. }
  rewrite At. exact (presize_header G m d a len base n M Slot Gate).
Qed.

Lemma presize_owned G m d a len base n :
  MemRel G m (dmem d) -> PresizeSlot G a len base -> presizeGate m a n = true ->
  exists old, load 8 (dmem d) (headerBase G a) = Some old.
Proof.
  intros M Slot Gate. eexists. exact (presize_header G m d a len base n M Slot Gate).
Qed.

Lemma presize_store_address d w :
  regs d RCX = w -> regs d RAX = W 0 ->
  addr d (Addr RCX (Some (RAX,Sc8)) 0) = w.
Proof.
  intros Base Zero. change (W (U (regs d RCX) + 0 + 8 * U (regs d RAX)) = w).
  now rewrite Zero, presize_zero_unsigned, Z.mul_0_r, !Z.add_0_r, W_U.
Qed.

End X64PresizeReads.
Print Assumptions X64PresizeReads.app_slot.
Print Assumptions X64PresizeReads.lam_slot.
Print Assumptions X64PresizeReads.forall_slot.
Print Assumptions X64PresizeReads.presize_input_any.
Print Assumptions X64PresizeReads.presize_length.
Print Assumptions X64PresizeReads.presize_base.
Print Assumptions X64PresizeReads.presize_read_header.
Print Assumptions X64PresizeReads.presize_owned.
