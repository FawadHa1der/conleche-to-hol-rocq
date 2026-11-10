(** Compose the real mode write with ca_setup on mapped, possibly nonzero
    memory. The byte postcondition keeps the original incoming caller state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64MemoryOwnership X64RegFrame X64FullFrame AguaLAbiStores
  AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiDescriptorMemory AguaLAbiHead AguaLAbiModeCode AguaLAbiExecute.
Import ListNotations X64Words X64 X64MemoryOwnership X64RegFrame X64FullFrame AguaLAbiStores
  AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiDescriptorMemory AguaLAbiHead AguaLAbiModeCode AguaLAbiExecute.
Unset Implicit Arguments.
Module AguaLAbiModeSetup.
Record ModeSetupEntered t off value original ready : Prop := {
  mode_setup_table : regs ready RDI=regs original R8;
  mode_setup_fuel : regs ready RSI=W (Z.of_nat AguaLAbiLayout.AguaLAbiLayout.abiFuelM);
  mode_setup_regs : forall r,r<>RAX -> r<>RDI -> r<>RSI -> regs ready r=regs original r;
  mode_setup_zmms : zmms ready=zmms original;
  mode_setup_memory : dmem ready=initializedMemory (regs original) t
    (store 8 (dmem original) (setupAddress original off) (U value))
}.
Theorem mode_setup_fits t off value original written : ModeEntered off value original written ->
  SetupFits t original -> SetupFits t written.
Proof.
  intros Entered Fits; unfold SetupFits,HeadFitsW in *.
  rewrite (full_regs (mode_frame _ _ _ _ Entered) R9),(full_regs (mode_frame _ _ _ _ Entered) RSI),
    (full_regs (mode_frame _ _ _ _ Entered) RCX) by discriminate; exact Fits.
Qed.
Theorem mode_setup_owned t off value original written : ModeEntered off value original written ->
  SetupOwned 0 (abiVals t) original -> SetupOwned 0 (abiVals t) written.
Proof.
  intros Entered Own i I; unfold setupAddress.
  rewrite (full_regs (mode_frame _ _ _ _ Entered) R8) by discriminate.
  rewrite (mode_memory _ _ _ _ Entered); eapply ownership_load; [apply store_ownership|apply Own,I].
Qed.
Theorem mode_setup_fields t off value original written ready :
  ModeEntered off value original written -> SetupExecuted t written ready -> ModeSetupEntered t off value original ready.
Proof.
  intros Entered Executed; constructor.
  - rewrite (executed_table _ _ _ Executed),(full_regs (mode_frame _ _ _ _ Entered) R8) by discriminate; reflexivity.
  - exact (executed_fuel _ _ _ Executed).
  - intros r A D I; rewrite (executed_regs _ _ _ Executed r A D I); apply (full_regs (mode_frame _ _ _ _ Entered)),A.
  - rewrite (executed_zmms _ _ _ Executed); exact (full_zmms (mode_frame _ _ _ _ Entered)).
  - rewrite (executed_memory _ _ _ Executed),(mode_memory _ _ _ _ Entered); unfold initializedMemory.
    apply setup_memory_registers; [intros r A; apply (full_regs (mode_frame _ _ _ _ Entered)),A|apply abi_values_no_rax].
Qed.
Print Assumptions mode_setup_fields.
End AguaLAbiModeSetup.
