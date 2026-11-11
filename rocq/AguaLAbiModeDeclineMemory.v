(** A mode write retains the physical caller word and the setup guards'
    incoming fields. These facts cover rejected buffer lengths as well as
    successful setup; the write itself uses the actual global address. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64FullFrame
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLAbiHead AguaLAbiModeCode AguaLAbiModeMemory AguaLAbiGlobalCell AguaLAbiStoreStep AguaLExternalMask.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64FullFrame
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLAbiHead AguaLAbiModeCode AguaLAbiModeMemory AguaLAbiGlobalCell AguaLAbiStoreStep AguaLExternalMask.
Unset Implicit Arguments.
Module AguaLAbiModeDeclineMemory.
Local Opaque Nat.pow abiSlot abiNeed.
Theorem mode_setup_bad t off value original written : ModeEntered off value original written ->
  ~SetupFits t original -> ~SetupFits t written.
Proof.
  intros Written Bad Fits; apply Bad; unfold SetupFits,HeadFitsW in *.
  rewrite (full_regs (mode_frame _ _ _ _ Written) R9),
    (full_regs (mode_frame _ _ _ _ Written) RSI),(full_regs (mode_frame _ _ _ _ Written) RCX) in Fits by discriminate.
  exact Fits.
Qed.
Theorem mode_write_return t base size ip pp sp input pins target original written g value :
  abiTabOk t=true -> AbiCall base size ip pp sp input pins target original -> (abiNeed t<=size)%nat -> (g<ng t)%nat ->
  ModeEntered (abiGlobalOffset t g) value original written ->
  load 8 (dmem written) (regs written RSP)=Some (U target).
Proof.
  intros Check Call Need Gg Written.
  rewrite (full_regs (mode_frame _ _ _ _ Written) RSP) by discriminate.
  rewrite (call_stack Call),(mode_memory _ _ _ _ Written).
  rewrite (@abi_global_setup_address t original base ip (List.length input) pp (List.length pins) g)
    by exact (setup_register_base _ _ _ _ _ _ (call_registers Call)).
  rewrite <-(call_return Call); apply load_ext; intros j J; rewrite address_offset.
  apply store_word_frame; intros k K Same.
  apply (abi_global_caller_away t base size ip pp sp input pins target original g (sp+j)
    Check Call Need Gg ltac:(pose proof (call_stack_room Call); lia)).
  exists k; split; assumption.
Qed.
Theorem mode_write_mask off value original written P : ModeEntered off value original written ->
  (forall q,P q -> ~X64Frames.X64Frames.region (setupAddress original off) 8 q) ->
  MemoryOn P (dmem original) (dmem written).
Proof.
  intros Written Outside; rewrite (mode_memory _ _ _ _ Written); constructor; [apply store_ownership|].
  intros q Q; apply store_word_frame; intros j J Same; apply (Outside q Q); exists j; split; assumption.
Qed.
Print Assumptions mode_write_return.
End AguaLAbiModeDeclineMemory.
