(** Discharge ca_drv_done's physical load/PUSH requirements from the
    preserved driver state and original external ABI. This connects either
    completed compiler phase to the actual external restore/RET proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Frames X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLExternalMemoryFrame AguaLCompilerOutcome AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiCall AguaLDriverSavedWords AguaLDriverRestore AguaLDriverFinish AguaLDriverFinishRun
  AguaLDriverFirstReturned AguaLDriverNextState.
Import ListNotations X64Words X64 X64Layout X64Frames X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLExternalMemoryFrame AguaLCompilerOutcome AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiCall AguaLDriverSavedWords AguaLDriverRestore AguaLDriverFinish AguaLDriverFinishRun
  AguaLDriverFirstReturned AguaLDriverNextState.
Unset Implicit Arguments.
Module AguaLDriverFinishPreserved.
Local Opaque Nat.pow abiSlot abiNeed.
Theorem driver_finish_preserved program (h:Host program) G t site base size ip pp sp input pins target original d r :
  AbiCall base size ip pp sp input pins target original -> LayoutOk G ->
  HeapDisjointAddresses G (region (address sp) 8) -> DriverPreserved t base sp original target d ->
  ProgramOutcome G r d -> Segment program site (driverFinishCode (address (abiNeed t))) ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State d (addrOf h site)).
Proof.
  intros Call Layout Safe Preserved Outcome Code.
  pose proof (driver_preserved_stack _ _ _ _ _ _ Preserved) as Stack.
  assert (Slot:callSP d=address sp).
  { change (callSP (driverNextState d)=address sp); apply driver_second_call_address,Stack. }
  destruct (@driver_located_reads t base (regs original R15) target d
    (driver_preserved_base _ _ _ _ _ _ Preserved) (driver_preserved_words _ _ _ _ _ _ Preserved)) as [Target Saved].
  eapply (@driver_finish_run program h G sp original d (address (abiNeed t)) target site r).
  - exact Layout.
  - exact Target.
  - exact Saved.
  - rewrite Slot; eapply ownership_load; [exact (driver_preserved_ownership _ _ _ _ _ _ Preserved)|].
    exists (U target); exact (call_return Call).
  - rewrite Slot; exact Safe.
  - exact Stack.
  - exact (driver_preserved_rbx _ _ _ _ _ _ Preserved).
  - exact (driver_preserved_r12 _ _ _ _ _ _ Preserved).
  - exact (driver_preserved_r13 _ _ _ _ _ _ Preserved).
  - exact (driver_preserved_r14 _ _ _ _ _ _ Preserved).
  - exact (driver_preserved_rbp _ _ _ _ _ _ Preserved).
  - exact Outcome.
  - exact Code.
Qed.
Print Assumptions driver_finish_preserved.
End AguaLDriverFinishPreserved.
