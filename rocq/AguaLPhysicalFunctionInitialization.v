(** Complete physical compiler state after the exact initialization code.
    The representation is for the selectively initialized source state;
    definite-assignment relates it to the canonical zero-initialized entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Ownership
  AguaL AguaLBce AguaLBceFacts AguaLBceConnect AguaLCompileContext AguaLTable AguaLFlowState AguaLCompilerState
  AguaLFunctionAllocationFacts AguaLReservedFrameRegisters AguaLDefAssignEntry AguaLParameterEntry
  AguaLFunctionLocals AguaLFullFunctionEntry AguaLTightFunctionEntry AguaLPhysicalInitializationPost
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalRelative AguaLTemporaryFit
  AguaLPhysicalStackFit AguaLStatementPost AguaLFramedState AguaLFunctionReturnRefinement.
Import X64Words X64 X64Hoare X64Ownership
  AguaLBce AguaLBceFacts AguaLBceConnect AguaLCompileContext AguaLTable AguaLFlowState AguaLCompilerState
  AguaLFunctionAllocationFacts AguaLReservedFrameRegisters AguaLDefAssignEntry AguaLParameterEntry
  AguaLFunctionLocals AguaLFullFunctionEntry AguaLTightFunctionEntry AguaLPhysicalInitializationPost
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalRelative AguaLTemporaryFit
  AguaLPhysicalStackFit AguaLStatementPost AguaLFramedState AguaLFunctionReturnRefinement.
Set Implicit Arguments.
Module AguaLPhysicalFunctionInitialization.
Theorem physical_function_initialization G c fd l d vs F budget : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F -> ParameterEntryPre c fd l d vs ->
  boundsFacts c=Some empty -> MinimumFacts (genContext c) l ->
  Triple (functionInitialization c fd) (fun u=>u=d)
    (fun u=>FramedState G c (entrySource fd l vs) u F budget /\ SPost G F d u /\
      Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd) vs (AguaL.heap l) (entrySource fd l vs)).
Proof.
  intros L Memory Table R Bounds Local Temps Slots Pre Facts Minimum.
  pose proof (@function_allocation_good c fd (pe_allocation Pre) (pe_tier Pre)) as Good.
  pose proof (@function_control_allocation c fd (pe_allocation Pre)) as Control.
  pose proof (@function_initialization_tight c fd l d vs Pre) as Init.
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Init)].
  intros u [Entry Keep].
  destruct (@physical_initialization_post G c fd l d u F L Memory Bounds (pe_nlocals Pre) Slots Good Control (tfe_frame Entry) Keep) as [Mem Post].
  pose proof (proj1 (tfe_initialized Entry)) as Heap.
  assert (Mem':MemRel G (AguaL.heap (entrySource fd l vs)) (dmem u)) by (rewrite Heap; exact Mem).
  split; [|split; [exact Post|exact (tfe_initialized Entry)]]; constructor.
  - exact Mem'.
  - constructor.
    + eapply fit_stack_state; [exact L|exact Mem'|exact Table|rewrite (sp_table Post); exact R|
        eapply frame_bounds_spost; [exact Bounds|exact Post]|exact Local|exact Temps|exact Slots|
        exact (tfe_locals Entry)|exact Good|exact (tfe_cached Entry)].
    + apply physical_relative_table; [exact L|rewrite (sp_table Post); exact R].
    + split; [rewrite Facts; apply holds_empty|].
      intros a; change (Z.of_nat (tMinimum (tab c) a)<=Z.of_nat (List.length (AguaL.words (AguaL.heap (entrySource fd l vs)) a)))%Z.
      rewrite Heap; exact (Minimum a).
  - rewrite (sp_table Post); exact R.
  - eapply frame_bounds_spost; [exact Bounds|exact Post].
  - exact Local.
  - exact Temps.
  - exact Slots.
  - exact Control.
Qed.
Print Assumptions physical_function_initialization.
End AguaLPhysicalFunctionInitialization.
