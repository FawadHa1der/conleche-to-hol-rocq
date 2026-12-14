(** Lifting the complete ABI postcondition to memory containing the image.
    The source heap, including every declared array and global, is unchanged.
    The compiler's memory observations all inspect owned bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64MemoryOwnership X64CodeOverlay
  AguaL AguaLCompileContext AguaLPhysicalMemory AguaLCompilerOutcome AguaLTrampolineExit.
Import X64Words X64 X64MemoryOwnership X64CodeOverlay
  AguaLCompileContext AguaLPhysicalMemory AguaLCompilerOutcome AguaLTrampolineExit.
Unset Implicit Arguments.
Module AguaLReturnedOverlay.

Lemma memrel_overlay image G m logical physical :
  Overlay image logical physical ->
  MemRel G m logical -> MemRel G m physical.
Proof.
  intros O M.
  pose proof (overlay_extends image logical physical O) as Byte.
  assert (Word : forall a x, load 8 logical a = Some x -> load 8 physical a = Some x).
  { intros a x. exact (overlay_load image 8 logical physical a x O). }
  assert (OwnedAt : forall a, Owned logical a -> Owned physical a).
  { intros a [v At]. exists v. exact (Byte a v At). }
  constructor.
  - exact (mem_size8 M).
  - exact (mem_size64 M).
  - intros a Dom i v At. apply Byte. exact (mem_get8 M a Dom i At).
  - intros a Dom i v At. apply Word. exact (mem_get64 M a Dom i At).
  - apply Word. exact (mem_limit M).
  - intros p P. apply Word. exact (mem_base M P).
  - intros p P. apply Word. exact (mem_length M P).
  - intros p P B. apply Word. exact (mem_halves M P B).
  - intros i v At. apply Byte. exact (mem_rom M i At).
  - intros x X. apply OwnedAt, (mem_stack M), X.
  - intros x X. apply OwnedAt, (mem_result M), X.
  - intros g B. apply Word. exact (mem_global M B).
Qed.

Lemma program_results_overlay image G vs d u :
  DataOverlay image d u -> ProgramResults G vs d -> ProgramResults G vs u.
Proof.
  intros [Regs [_ [_ O]]] [Count Values]. split; [exact Count|].
  intros i Bound. specialize (Values i Bound).
  unfold ProgramResultAt in Values |- *. destruct (i <? maxRes)%nat.
  - rewrite <- Regs. exact Values.
  - exact (overlay_load image 8 (dmem d) (dmem u) _ _ O Values).
Qed.

Lemma program_outcome_overlay image G r d u :
  DataOverlay image d u -> ProgramOutcome G r d -> ProgramOutcome G r u.
Proof.
  intros Data [Fuel|Outcome].
  - left. rewrite <- (proj1 Data). exact Fuel.
  - right. destruct r as [[vs m]|e].
    + destruct Outcome as [Status [Values M]].
      split; [rewrite <- (proj1 Data); exact Status|]. split.
      * exact (program_results_overlay image G vs d u Data Values).
      * exact (memrel_overlay image G m (dmem d) (dmem u) (proj2 (proj2 (proj2 Data))) M).
    + destruct e; cbn [OutcomeRel] in Outcome |- *; try contradiction;
        rewrite <- (proj1 Data); exact Outcome.
Qed.

Theorem returned_overlay image G sp original physical target r s t :
  DataOverlay image original physical -> StateOverlay image s t ->
  ReturnedAt G sp original target r s -> ReturnedAt G sp physical target r t.
Proof.
  intros [Initial _] [PC Final] [At Return].
  split; [rewrite <- PC; exact At|].
  destruct Return as [Stack V15 BX V12 V13 V14 BP Outcome].
  constructor.
  - rewrite <- (proj1 Final). exact Stack.
  - rewrite <- (proj1 Final), <- Initial. exact V15.
  - rewrite <- (proj1 Final), <- Initial. exact BX.
  - rewrite <- (proj1 Final), <- Initial. exact V12.
  - rewrite <- (proj1 Final), <- Initial. exact V13.
  - rewrite <- (proj1 Final), <- Initial. exact V14.
  - rewrite <- (proj1 Final), <- Initial. exact BP.
  - exact (program_outcome_overlay image G r (machine s) (machine t) Final Outcome).
Qed.
End AguaLReturnedOverlay.
Print Assumptions AguaLReturnedOverlay.memrel_overlay.
Print Assumptions AguaLReturnedOverlay.program_outcome_overlay.
Print Assumptions AguaLReturnedOverlay.returned_overlay.
