(** Preserve arbitrary external saved bytes through the sequential entry.
    This derives the driver's saved-word frame from the actual store effect
    already established by seq_entry_execute. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames AguaLTable
  AguaLPhysicalLayout AguaLPhysicalGlobalRegions AguaLProtectedMemory AguaLExternalMask
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiExternalMask AguaLAbiTail AguaLAbiGlobalRepresentation
  AguaLAbiSequential AguaLAbiSequentialInitialize AguaLAbiSequentialGlobals AguaLAbiSequentialExecute.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames AguaLTable
  AguaLPhysicalLayout AguaLPhysicalGlobalRegions AguaLProtectedMemory AguaLExternalMask AguaLAbiStores
  AguaLAbiStoreMemory AguaLAbiExternalMask AguaLAbiTail AguaLAbiGlobalRepresentation AguaLAbiSequential
  AguaLAbiSequentialInitialize AguaLAbiSequentialGlobals AguaLAbiSequentialExecute.
Unset Implicit Arguments.
Module AguaLAbiSequentialExternal.
Theorem seq_global_external G g value raw P : LayoutOk G -> (g<ng (layoutTable G))%nat ->
  OutsideLayout G P ->
  MemoryOn P raw (store 8 raw (address (globalAddress G g)) (U value)).
Proof.
  intros Layout Gg Outside; constructor; [apply store_ownership|].
  intros q Q; apply store_outside; intros j J Same; apply (Outside q Q).
  eapply global_region_writable; [exact Layout|exact Gg|exists j; auto].
Qed.
Theorem seq_globals_external G mode plo phi d P : LayoutOk G ->
  (mode<ng (layoutTable G))%nat -> (plo<ng (layoutTable G))%nat -> (phi<ng (layoutTable G))%nat ->
  OutsideLayout G P -> MemoryOn P (dmem d) (dmem (seqGlobalsState G mode plo phi d)).
Proof.
  intros Layout Mode Lo Hi Outside; cbn [seqGlobalsState abiWritten setReg setMem dmem].
  pose proof (seq_global_external G plo (regs d RSI) (dmem d) P Layout Lo Outside) as First.
  pose proof (seq_global_external G phi (regs d RDX)
    (store 8 (dmem d) (address (globalAddress G plo)) (U (regs d RSI))) P Layout Hi Outside) as Second.
  pose proof (seq_global_external G mode (W 2)
    (store 8 (store 8 (dmem d) (address (globalAddress G plo)) (U (regs d RSI)))
      (address (globalAddress G phi)) (U (regs d RDX))) P Layout Mode Outside) as Third.
  exact (memory_on_trans (memory_on_trans First Second) Third).
Qed.
Theorem seq_entered_external t base sp mode plo phi out hdrf ctlf hw m original ready P :
  SeqEntered t base sp mode plo phi out hdrf ctlf hw m original ready ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  OutsideLayout (seqLayout t base out hdrf ctlf hw) P -> OutsideInitialization t (regs original) P ->
  MemoryOn P (dmem original) (dmem ready).
Proof.
  intros Entered Mode Lo Hi Outside InitOutside.
  pose proof (seq_entered_layout _ _ _ _ _ _ _ _ _ _ _ _ _ Entered) as Layout.
  destruct (seq_entered_effect _ _ _ _ _ _ _ _ _ _ _ _ _ Entered) as [initialized [Stored ->]].
  destruct (setup_enter_fields (seqGlobalsState (seqLayout t base out hdrf ctlf hw) mode plo phi initialized))
    as [_ [_ [Bytes _]]]; rewrite Bytes.
  eapply memory_on_trans with (b:=dmem initialized).
  - rewrite (setup_stores_memory Stored); apply seq_initialization_mask,InitOutside.
  - apply seq_globals_external; assumption.
Qed.
Print Assumptions seq_entered_external.
End AguaLAbiSequentialExternal.
