(** The actual stage-A mode store denotes source setGlobal while preserving
    caller-stack bytes through initialization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Frames
  AguaL AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiInitialHeap
  AguaLAbiCall AguaLAbiCallerMemory AguaLAbiRegionMemory AguaLAbiGlobalCell AguaLAbiStorePoint
  AguaLAbiGlobalMemory AguaLAbiModeSetup.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Frames
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiInitialHeap
  AguaLAbiCall AguaLAbiCallerMemory AguaLAbiRegionMemory AguaLAbiGlobalCell AguaLAbiStorePoint
  AguaLAbiGlobalMemory AguaLAbiModeSetup.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiModeMemory.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem abi_global_caller_away t base size inputPointer pinPointer sp input pins target original g x :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target original -> abiNeed t<=size ->
  g<ng t -> sp-24<=x<sp+8 ->
  ~region (address (globalAddress (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) g)) 8 (address x).
Proof.
  intros Check Call Need Gg X; pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  apply global_region_away; [eapply abi_layout_correct; eassumption|exact Gg|pose proof (call_stack_fit Call); lia|].
  intro Cell; assert (InGlobal (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) x) as Global.
  { unfold GlobalCell,globalAddress in Cell; unfold InGlobal; cbn [abiLayout layoutTable] in *; lia. }
  pose proof (@abi_table_region t base size inputPointer (List.length input) pinPointer (List.length pins) x Check Geometry (global_in_table Global)).
  destruct (call_caller Call X) as [_ [Away _]]; lia.
Qed.
Theorem abi_global_initialized_return t base size inputPointer pinPointer sp input pins target original g value :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target original -> abiNeed t<=size -> g<ng t ->
  load 8 (initializedMemory (regs original) t (store 8 (dmem original)
    (address (globalAddress (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) g)) (U value)))
    (address sp)=Some (U target).
Proof.
  intros Check Call Need Gg.
  rewrite <-(@abi_initialized_return t base size inputPointer pinPointer sp input pins target original Check Call Need).
  apply load_ext; intros j J; rewrite address_offset.
  unfold initializedMemory; apply setup_memory_point,store_outside; intros k K Same.
  apply (abi_global_caller_away t base size inputPointer pinPointer sp input pins target original g (sp+j)
    Check Call Need Gg ltac:(pose proof (call_stack_room Call); lia)).
  exists k; auto.
Qed.
Theorem mode_setup_represents t base size inputPointer pinPointer sp input pins target original ready g value :
  abiTabOk t=true -> abiIO t=true -> AbiCall base size inputPointer pinPointer sp input pins target original ->
  abiNeed t<=size -> g<ng t -> ModeSetupEntered t (abiGlobalOffset t g) value original ready ->
  MemRel (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))
    (AguaL.setGlobal (initialHeap t input pins) g value) (dmem ready).
Proof.
  intros Check IO Call Need Gg Ready; rewrite (mode_setup_memory _ _ _ _ _ Ready).
  rewrite (@abi_global_setup_address t original base inputPointer (List.length input) pinPointer (List.length pins) g)
    by exact (setup_register_base _ _ _ _ _ _ (call_registers Call)).
  eapply abi_global_memory; [exact Check|exact IO|exact Gg|eapply abi_call_geometry; eassumption|
    exact (call_registers Call)|exact (call_zero Call)|exact (call_input Call)|exact (call_pins Call)].
Qed.
Print Assumptions mode_setup_represents.
End AguaLAbiModeMemory.
