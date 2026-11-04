(** Close the body/default-results/epilogue boundary with a genuine RET.
    The source signal selects retVal; the target is the original memory word,
    preserved by the actual compiler's protected-memory invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64ReturnHoare
  AguaL AguaLCompileContext AguaLCompileFunction AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame
  AguaLStatementPost AguaLPhysicalReturn AguaLPhysicalReturnAddress AguaLPhysicalEpilogue
  AguaLFunctionBodyContract AguaLFunctionReturnContract.
Import X64Words X64 X64Layout X64Hoare X64ReturnHoare
  AguaLCompileContext AguaLCompileFunction AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame
  AguaLStatementPost AguaLPhysicalReturn AguaLPhysicalReturnAddress AguaLPhysicalEpilogue
  AguaLFunctionBodyContract AguaLFunctionReturnContract.
Set Implicit Arguments.
Module AguaLFunctionReturnRefinement.
Lemma frame_bounds_spost G d u F : FrameBounds G d F -> SPost G F d u -> FrameBounds G u F.
Proof. intros B P; unfold FrameBounds; rewrite (spost_top P),(sp_stack P); exact B. Qed.
Theorem function_tail_refines G c p fuel l d fd target : LayoutOk G -> FrameBounds G d (physicalFunctionFrame fd) ->
  load 8 (dmem d) (address (frameTop d (physicalFunctionFrame fd)))=Some (U target) ->
  FunctionCommandsRefines G c p fuel l d (physicalFunctionFrame fd) fd -> FunctionTailRefines G c p fuel l d fd target.
Proof.
  intros L Bounds Return Body prog h k K Code Conts.
  eapply Body; [eapply segment_app_left; exact Code|]; constructor.
  - intros signal l' u Run Memory Post Results.
    assert (ReturnU:load 8 (dmem u) (address (frameTop u (physicalFunctionFrame fd)))=Some (U target)).
    { rewrite (spost_top Post),(@protected_return_word G d u (physicalFunctionFrame fd) L Bounds Post); exact Return. }
    eapply (@physical_epilogue G c fd l' u target (AguaL.retVal signal) L (frame_bounds_spost Bounds Post) Memory Results ReturnU).
    + eapply segment_app_right; exact Code.
    + reflexivity.
    + intros v [Mem [Returned Values]]; eapply function_return_success; [exact Conts|exact Run|exact Mem| |exact Values].
      eapply spost_trans_t; [exact Post|exact Returned].
  - intros e u Run Plain Post; eapply function_return_error; [exact Conts|exact Run|exact Plain|exact Post].
  - intros v u Run Post Value; eapply function_return_abort; [exact Conts|exact Run|exact Post|exact Value].
  - intros u Post; eapply function_return_exhausted; [exact Conts|exact Post].
Qed.
Print Assumptions function_tail_refines.
End AguaLFunctionReturnRefinement.
