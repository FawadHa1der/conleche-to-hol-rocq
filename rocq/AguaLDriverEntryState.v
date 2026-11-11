(** Concrete memory and register effects of the driver's initial block.
    The two saved words are obtained by the actual nonoverlapping stores,
    so subsequent call frames can recover the original caller values. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaLDriverSavedWords AguaLDriverEntry.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaLDriverSavedWords AguaLDriverEntry.
Set Implicit Arguments.
Module AguaLDriverEntryState.
Lemma driver_initial_address d base need off : regs d R8=address base ->
  addr (driverInitialPointer d (address need)) (slot RAX (Z.of_nat off))=address (base+need+off).
Proof.
  intro Base.
  assert (Add:add (regs d R8) (address need)=address (base+need)).
  { rewrite Base; unfold add,address; rewrite !U_W,W_add_mod,Z.add_comm,W_add_mod,Z.add_comm,Nat2Z.inj_add; reflexivity. }
  unfold addr,slot; cbn [X64.base index displacement].
  change (W (U (add (regs d R8) (address need))+Z.of_nat off+0)=address (base+need+off)).
  rewrite Add,Z.add_0_r; unfold address; rewrite U_W,W_add_mod,!Nat2Z.inj_add; reflexivity.
Qed.
Theorem driver_ready_memory d base need target : regs d R8=address base ->
  dmem (driverEntryReady d (address need) target)=
    store 8 (store 8 (dmem d) (address (base+need)) (U (regs d R15)))
      (address (base+need+8)) (U target).
Proof.
  intro Base.
  change (store 8 (store 8 (dmem d) (addr (driverInitialPointer d (address need)) (slot RAX 0)) (U (regs d R15)))
    (addr (driverInitialPointer d (address need)) (slot RAX 8)) (U target)=
    store 8 (store 8 (dmem d) (address (base+need)) (U (regs d R15)))
      (address (base+need+8)) (U target)).
  pose proof (@driver_initial_address d base need 0 Base) as Zero.
  pose proof (@driver_initial_address d base need 8 Base) as Eight.
  change (addr (driverInitialPointer d (address need)) (slot RAX 0)=address (base+need+0)) in Zero.
  change (addr (driverInitialPointer d (address need)) (slot RAX 8)=address (base+need+8)) in Eight.
  rewrite Zero,Eight,Nat.add_0_r; reflexivity.
Qed.
Theorem driver_ready_words t d base target : regs d R8=address base ->
  DriverWords t base (regs d R15) target (dmem (driverEntryReady d (address (abiNeed t)) target)).
Proof.
  intro Base; unfold DriverWords; rewrite (@driver_ready_memory d base (abiNeed t) target Base); split.
  - rewrite store_preserves_disjoint_word; [apply load_store_word|].
    replace (address (base+abiNeed t+8)) with (offset (address (base+abiNeed t)) (8*1))
      by (rewrite address_offset; reflexivity).
    replace (address (base+abiNeed t)) with (offset (address (base+abiNeed t)) (8*0)) at 2
      by (rewrite offset_zero; reflexivity).
    apply array_words_disjoint; unfold wordModulus; lia.
  - apply load_store_word.
Qed.
Theorem driver_ready_registers d need target :
  regs (driverEntryReady d need target) R15=regs d R8 /\
  regs (driverEntryReady d need target) R9=need /\
  regs (driverEntryReady d need target) RSP=add (regs d RSP) (W 8) /\
  (forall r,r<>RAX -> r<>R11 -> r<>R15 -> r<>R9 -> r<>RSP ->
    regs (driverEntryReady d need target) r=regs d r).
Proof.
  repeat split; try reflexivity; intros r AX V11 V15 V9 SP.
  destruct r; try contradiction; reflexivity.
Qed.
Print Assumptions driver_ready_words.
End AguaLDriverEntryState.
