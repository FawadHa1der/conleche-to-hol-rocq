(** The stage-A mode update preserves the real caller/frame preconditions.
    Every trampoline premise is still derived from the original ABI call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineSaved AguaLAbiLayout AguaLAbiArrayBounds AguaLAbiRegionMemory
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiCall AguaLAbiCallerLayout AguaLAbiCallerMemory
  AguaLAbiStoreStep AguaLAbiStorePoint AguaLAbiGlobalCell AguaLAbiModeSetup AguaLAbiModeMemory.
Import ListNotations X64Words X64 X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineSaved AguaLAbiLayout AguaLAbiArrayBounds AguaLAbiRegionMemory
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiCall AguaLAbiCallerLayout AguaLAbiCallerMemory
  AguaLAbiStoreStep AguaLAbiStorePoint AguaLAbiGlobalCell AguaLAbiModeSetup AguaLAbiModeMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiModeTrampoline.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem mode_trampoline_input t base size inputPointer pinPointer sp input pins target original ready g value :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target original -> abiNeed t<=size -> g<ng t ->
  ModeSetupEntered t (abiGlobalOffset t g) value original ready ->
  TrampolineInput (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) [] sp target ready.
Proof.
  intros Check Call Need Gg Ready.
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  destruct Ready as [Table Fuel Registers Vectors Bytes].
  pose proof (call_region_fit Call) as RegionFit; pose proof (call_stack_fit Call) as StackFit.
  constructor.
  - rewrite Table,(setup_register_base _ _ _ _ _ _ (call_registers Call)),address_value; [reflexivity|lia].
  - rewrite Registers by discriminate; rewrite (call_stack Call),address_value; [reflexivity|lia].
  - exact (call_stack_room Call).
  - exact StackFit.
  - intros x X; split.
    + rewrite Bytes; unfold initializedMemory; eapply setup_lifts_ownership; [apply store_ownership|].
      eapply abi_initialized_caller_owned; eassumption.
    + eapply abi_caller_separation; eassumption.
  - intros x X; split.
    + rewrite Bytes; unfold initializedMemory; eapply setup_lifts_ownership; [apply store_ownership|].
      eapply abi_initialized_save_owned; eassumption.
    + destruct (abi_save_separation t base size inputPointer (List.length input) pinPointer (List.length pins) x Check Geometry X) as [Stack Arrays].
      split; [exact Stack|]; split; [exact Arrays|]. eapply abi_save_caller_separation; eassumption.
  - rewrite abi_table_size; pose proof (@abi_table_region_bound t base size inputPointer (List.length input) pinPointer (List.length pins) Check Geometry); lia.
  - rewrite Bytes; pose proof (initialized_descriptors t (regs original) base inputPointer (List.length input) pinPointer (List.length pins)
      (store 8 (dmem original) (setupAddress original (abiGlobalOffset t g)) (U value)) Check (call_registers Call)) as Descriptors.
    pose proof (abi_descriptor_top _ _ Descriptors) as Top.
    unfold tableCell in Top; rewrite Z.add_0_r in Top; exact Top.
  - intros j J; cbn in J; lia.
  - reflexivity.
  - rewrite Bytes,(@abi_global_setup_address t original base inputPointer (List.length input) pinPointer (List.length pins) g)
      by exact (setup_register_base _ _ _ _ _ _ (call_registers Call)).
    eapply abi_global_initialized_return; eassumption.
Qed.
Print Assumptions mode_trampoline_input.
End AguaLAbiModeTrampoline.
