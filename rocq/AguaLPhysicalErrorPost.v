(** Every concrete compileE error path preserves the full physical memory
    relation and the upstream caller/error postcondition. The frame comes
    from the structural instruction proof, not from the weaker Exits result. *)
From Stdlib Require Import Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64Ownership X64BranchHoare X64FrameExit
  AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLFramedErrorContract AguaLExprErrorFrames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLPhysicalStackState
  AguaLPhysicalMemoryFrame AguaLPhysicalEvaluation AguaLStatementPost.
Import X64Words X64 X64Frames X64Ownership X64BranchHoare X64FrameExit
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLFramedErrorContract AguaLExprErrorFrames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLPhysicalStackState
  AguaLPhysicalMemoryFrame AguaLPhysicalEvaluation AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalErrorPost.
Theorem physical_evaluation_error G c l d F budget e k err : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  (localsCount c+budget<=F)%nat -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  exprWF (localsCount c) (layoutTable G) e=true -> (k+tempsE e<=budget)%nat -> AguaL.evalE e l=AguaL.Error err ->
  BranchTriple (compileE (exprContext c) e k) "ca_error"%string true (fun u=>u=d)
    (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u).
Proof.
  intros L M T R B Fit Loc Alloc Cache WF Bound Eval.
  pose proof (@physical_evaluation_state G c l d F budget L M T R B Fit Loc Alloc Cache) as State.
  pose proof (@evaluation_expr_pre c (layoutTable G) (layoutWorld G) l d budget e k State WF Bound) as P.
  pose proof (@compileE_error_frame (exprContext c) (layoutWorld G) l e k budget d err Eval P) as Exit.
  eapply branch_weaken; [intros u Eq; exact Eq| |exact (frame_exits_keeps Exit)].
  intros u [Fm Keep]; split.
  - eapply physical_memory_frame; [exact L|exact M| |exact Fm|exact Keep].
    unfold footprint; eapply temporary_stack_addresses; [exact L|exact B|change (localsCount c+k+tempsE e<=F)%nat; lia].
  - eapply (@expression_spost G c d u F e k); [exact L|exact B|lia|exact Fm|exact Keep].
Qed.
Theorem physical_error_gpost G c l d F budget e k err : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  (localsCount c+budget<=F)%nat -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  exprWF (localsCount c) (layoutTable G) e=true -> (k+tempsE e<=budget)%nat -> AguaL.evalE e l=AguaL.Error err ->
  BranchTriple (compileE (exprContext c) e k) "ca_error"%string true (fun u=>u=d)
    (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u).
Proof.
  intros L M T R B Fit Loc Alloc Cache WF Bound Eval.
  eapply branch_weaken with (Q:=fun u=>MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u); [intros u Eq; exact Eq|intros u [M' S]; split; [exact M'|apply spost_gpost,S]|].
  eapply physical_evaluation_error; eauto.
Qed.
Print Assumptions physical_error_gpost.
End AguaLPhysicalErrorPost.
