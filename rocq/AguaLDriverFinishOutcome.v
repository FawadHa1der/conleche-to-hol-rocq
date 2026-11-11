(** ca_drv_done preserves the complete compiled result, not only RAX.
    PUSH restores the external return word outside the represented heap;
    all six result registers and table-resident results are retained. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64CallHoare X64Ownership X64MemoryOwnership
  AguaLCompileContext AguaLPhysicalLayout AguaLCompilerOutcome AguaLExternalMemoryFrame
  AguaLOutcomeMemoryFrame AguaLDriverRestore AguaLDriverFinish.
Import X64Words X64 X64Frames X64RegFrame X64CallHoare X64Ownership X64MemoryOwnership
  AguaLCompileContext AguaLPhysicalLayout AguaLCompilerOutcome AguaLExternalMemoryFrame
  AguaLOutcomeMemoryFrame AguaLDriverRestore AguaLDriverFinish.
Set Implicit Arguments.
Module AguaLDriverFinishOutcome.
Lemma driver_restore_outcome G r d need target saved15 :
  ProgramOutcome G r d -> ProgramOutcome G r (driverRestored d need target saved15).
Proof.
  intro Outcome; eapply program_outcome_frame with (d:=d); [reflexivity|reflexivity|reflexivity| |exact Outcome].
  intros [|[|[|[|[|i]]]]]; reflexivity.
Qed.
Theorem driver_finish_outcome G r d need target saved15 :
  LayoutOk G -> HeapDisjointAddresses G (region (callSP d) 8) ->
  ProgramOutcome G r d -> ProgramOutcome G r (driverFinished d need target saved15).
Proof.
  intros Layout Safe Outcome.
  assert (Restored:ProgramOutcome G r (driverRestored d need target saved15))
    by (apply driver_restore_outcome,Outcome).
  assert (Pushed:ProgramOutcome G r (driverPushed d need target saved15)).
  { unfold driverPushed; eapply program_outcome_memory_frame with
      (d:=driverRestored d need target saved15) (A:=oneReg RSP) (B:=region (callSP d) 8).
    - exact Layout.
    - exact Safe.
    - exact (call_effects (driverRestored d need target saved15) target).
    - apply store_ownership.
    - reflexivity.
    - reflexivity.
    - intros [|[|[|[|[|i]]]]]; reflexivity.
    - exact Restored. }
  unfold driverFinished; eapply program_outcome_frame with (d:=driverPushed d need target saved15);
    [reflexivity|reflexivity|reflexivity| |exact Pushed].
  intros [|[|[|[|[|i]]]]]; reflexivity.
Qed.
Print Assumptions driver_finish_outcome.
End AguaLDriverFinishOutcome.
