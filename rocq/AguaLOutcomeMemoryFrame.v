(** External stack writes preserve the full result ABI, including result
    words in the table and the returned heap. Register equalities and
    physical write-set separation suffice; no execution is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64FullFrame X64Ownership
  AguaL AguaLCompileContext AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalResultRegions AguaLExternalMemoryFrame AguaLCompilerOutcome.
Import X64Words X64 X64Memory X64Frames X64FullFrame X64Ownership
  AguaLCompileContext AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalResultRegions AguaLExternalMemoryFrame AguaLCompilerOutcome.
Set Implicit Arguments.
Module AguaLOutcomeMemoryFrame.
Theorem program_outcome_memory_frame G r d u A B :
  LayoutOk G -> HeapDisjointAddresses G B -> FullFrame A B d u -> Keeps d u ->
  regs u RAX=regs d RAX -> regs u RDX=regs d RDX ->
  (forall i,regs u (resReg i)=regs d (resReg i)) ->
  ProgramOutcome G r d -> ProgramOutcome G r u.
Proof.
  intros Layout Safe Frame Owned RAX RDX Values [Fuel|Outcome].
  - left; rewrite RDX; exact Fuel.
  - right; destruct r as [[vs m]|error].
    + destruct Outcome as [Status [[Count Results] Memory]]; split; [rewrite RDX; exact Status|split].
      * split; [exact Count|]; intros i I; specialize (Results i I).
        unfold ProgramResultAt in *; destruct (i<?maxRes)%nat eqn:Small.
        -- rewrite Values; exact Results.
        -- rewrite (@frame_load B (registerPart d u) u _ 8 (full_memory_part Frame)); [exact Results|].
           apply Nat.ltb_ge in Small.
           eapply heap_safe_word; [exact Layout|exact Safe|].
           intros j J; apply result_in_table,result_cell; lia.
      * eapply external_memory_full_frame; eassumption.
    + destruct error; try contradiction; cbn [OutcomeRel] in *; rewrite RDX,RAX; exact Outcome.
Qed.
Print Assumptions program_outcome_memory_frame.
End AguaLOutcomeMemoryFrame.
