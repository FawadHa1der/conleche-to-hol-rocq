(** The exact initialization stores and mode cell preserve every byte
    outside their write intervals, including the driver's saved words. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64MemoryOwnership
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiStoreStep
  AguaLAbiDescriptorMemory AguaLAbiModeSetup AguaLExternalMask.
Import ListNotations X64Words X64 X64Memory X64Frames X64MemoryOwnership
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiStoreStep
  AguaLAbiDescriptorMemory AguaLAbiModeSetup AguaLExternalMask.
Unset Implicit Arguments.
Module AguaLAbiExternalMask.
Definition OutsideInitialization t registers (P:word->Prop) :=
  forall q,P q -> ~region (setupCell registers 0) (8*List.length (abiVals t)) q.
Theorem initialized_mask t registers m P : OutsideInitialization t registers P ->
  MemoryOn P m (initializedMemory registers t m).
Proof.
  intros Outside; constructor; [apply setup_stores_owned|].
  intros q Q; unfold initializedMemory; apply setup_memory_outside.
  intros j J Same; apply (Outside q Q); exists j; split; [exact J|exact Same].
Qed.
Theorem mode_setup_mask t off value original ready P :
  ModeSetupEntered t off value original ready -> OutsideInitialization t (regs original) P ->
  (forall q,P q -> ~region (setupAddress original off) 8 q) ->
  MemoryOn P (dmem original) (dmem ready).
Proof.
  intros Ready InitOutside ModeOutside; rewrite (mode_setup_memory _ _ _ _ _ Ready).
  eapply memory_on_trans.
  - constructor; [apply store_ownership|].
    intros q Q; apply store_outside; intros j J Same; apply (ModeOutside q Q).
    exists j; split; [exact J|exact Same].
  - apply initialized_mask,InitOutside.
Qed.
Print Assumptions mode_setup_mask.
End AguaLAbiExternalMask.
