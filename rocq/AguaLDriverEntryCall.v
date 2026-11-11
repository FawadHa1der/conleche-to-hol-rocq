(** Execute the driver's initial saves directly from the actual external
    call contract. Ownership and the POP read follow from the zero region
    and caller-window separation, not from extra memory hypotheses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Hoare X64StoreValues
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiMemoryFrame AguaLAbiDescriptorValues AguaLAbiCall
  AguaLDriverEntry AguaLDriverEntryState.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Hoare X64StoreValues
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiMemoryFrame AguaLAbiDescriptorValues AguaLAbiCall
  AguaLDriverEntry AguaLDriverEntryState.
Unset Implicit Arguments.
Module AguaLDriverEntryCall.
Local Opaque Nat.pow abiSlot abiNeed.
Lemma driver_saved_caller_disjoint t base size inputPointer pinPointer sp input pins target d :
  AbiCall base size inputPointer pinPointer sp input pins target d -> (drvNeed t<=size)%nat ->
  DisjointWords (address (base+abiNeed t)) (address sp).
Proof.
  intros Call Need i j I J Same; rewrite !address_offset in Same.
  pose proof (call_region_fit Call) as Region; pose proof (call_stack_fit Call) as Stack.
  unfold drvNeed in Need.
  apply address_injective in Same; [|lia|lia].
  destruct (call_caller Call (x:=(sp+j)%nat) ltac:(lia)) as [_ [Outside _]]; lia.
Qed.
Lemma driver_zero_word m base size x : ZeroRegion m base size ->
  (base<=x /\ x+8<=base+size)%nat -> exists old,load 8 m (address x)=Some old.
Proof.
  intros Zero Bounds; apply load_owned; intros j J; rewrite address_offset.
  exists (B 0); apply Zero; lia.
Qed.
Theorem driver_entry_from_call t base size inputPointer pinPointer sp input pins target d :
  AbiCall base size inputPointer pinPointer sp input pins target d -> (drvNeed t<=size)%nat ->
  Triple (driverEntryCode (address (abiNeed t))) (fun u=>u=d)
    (fun u=>u=driverEntryReady d (address (abiNeed t)) target).
Proof.
  intros Call Need.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  pose proof (@driver_initial_address d base (abiNeed t) 0 Base) as Zero.
  pose proof (@driver_initial_address d base (abiNeed t) 8 Base) as Eight.
  change (addr (driverInitialPointer d (address (abiNeed t))) (slot RAX 0)=address (base+abiNeed t+0)) in Zero.
  change (addr (driverInitialPointer d (address (abiNeed t))) (slot RAX 8)=address (base+abiNeed t+8)) in Eight.
  rewrite Nat.add_0_r in Zero.
  apply driver_entry_correct.
  - rewrite Zero; apply driver_zero_word with (base:=base) (size:=size);
      [exact (call_zero Call)|unfold drvNeed in Need; lia].
  - change (load 8 (store 8 (dmem d)
      (addr (driverInitialPointer d (address (abiNeed t))) (slot RAX 0)) (U (regs d R15)))
      (regs d RSP)=Some (U target)).
    rewrite Zero,(call_stack Call),store_preserves_disjoint_word.
    + exact (call_return Call).
    + eapply driver_saved_caller_disjoint; eassumption.
  - change (exists old,load 8 (store 8 (dmem d)
      (addr (driverInitialPointer d (address (abiNeed t))) (slot RAX 0)) (U (regs d R15)))
      (addr (driverInitialPointer d (address (abiNeed t))) (slot RAX 8))=Some old).
    rewrite Eight; eapply ownership_load; [apply store_ownership|].
    apply driver_zero_word with (base:=base) (size:=size);
      [exact (call_zero Call)|unfold drvNeed in Need; lia].
Qed.
Print Assumptions driver_entry_from_call.
End AguaLDriverEntryCall.
