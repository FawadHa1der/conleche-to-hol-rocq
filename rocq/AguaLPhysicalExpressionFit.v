(** Total compileE with the exact upstream TmpFit condition, including zero
    temporaries in a frameless leaf. Caller memory is protected on all exits. *)
From Stdlib Require Import Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64Ownership X64BranchHoare X64FrameExit
  AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLWFEvaluation AguaLBoundsOnly AguaLExprErrorFrames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalStackFit.
Import X64Words X64 X64Hoare X64Frames X64Ownership X64BranchHoare X64FrameExit
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLTier AguaLLocalState AguaLAllocationFacts
  AguaLTable AguaLCompilerWF AguaLEvaluationState AguaLWFEvaluation AguaLBoundsOnly AguaLExprErrorFrames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLPhysicalMemoryFrame
  AguaLProtectedMemory AguaLStatementPost AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalStackFit.
Set Implicit Arguments.
Module AguaLPhysicalExpressionFit.
Lemma fit_expression_post G c l d u F e k : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) -> FrameBounds G d F ->
  TmpFit (localsCount c) F k (tempsE e) -> Frame (footprint (exprContext c) d e k) d u -> Keeps d u ->
  MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u.
Proof.
  intros L M B Fit Fm K; split.
  - eapply physical_memory_frame; [exact L|exact M| |exact Fm|exact K]. unfold footprint; eapply fit_temporary_stack; eauto.
  - constructor.
    + exact (frame_rsp Fm).
    + apply (frame_regs Fm); unfold scratch; intuition discriminate.
    + exact (frame_r15 Fm).
    + rewrite (frame_regs Fm (r:=R14)) by (unfold scratch; intuition discriminate); lia.
    + eapply pres_of_memory_frame; [exact K|exact Fm|]. unfold footprint; eapply fit_temporary_writable; eauto.
Qed.
Theorem fit_physical_expression G c l d F budget e k : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d ->
  exprWF (localsCount c) (layoutTable G) e=true -> (k+tempsE e<=budget)%nat ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>Triple (compileE (exprContext c) e k) (fun u=>u=d)
      (fun u=>ValueFrame (footprint (exprContext c) d e k) d u value /\ MemRel G (AguaL.heap l) (dmem u) /\ SPost G F d u /\
        EvaluationState c (layoutTable G) (layoutWorld G) l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\
      BranchTriple (compileE (exprContext c) e k) "ca_error"%string true (fun u=>u=d)
        (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R B Local Fit Loc Alloc Cache WF Bound.
  pose proof (@fit_evaluation_state G c l d F budget L M T R B Local Fit Loc Alloc Cache) as State.
  pose proof (@evaluation_expr_pre c (layoutTable G) (layoutWorld G) l d budget e k State WF Bound) as Pre.
  assert (EFit : TmpFit (localsCount c) F k (tempsE e)) by (eapply tmp_fit_subrange; [exact Fit|lia|exact Bound]).
  pose proof (@well_formed_evaluation c (layoutTable G) (layoutWorld G) l d budget e k State WF Bound) as Eval.
  destruct (AguaL.evalE e l) as [value|err] eqn:Run.
  - eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Eval)].
    intros u [[Value State'] Keep]; split; [exact Value|].
    destruct (@fit_expression_post G c l d u F e k L M B EFit (value_frame Value) Keep) as [M' Post]; auto.
  - split; [eapply evalE_error_is_bounds,Run|].
    pose proof (@compileE_error_frame (exprContext c) (layoutWorld G) l e k budget d err Run Pre) as Exit.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (frame_exits_keeps Exit)].
    intros u [Fm Keep]; destruct (@fit_expression_post G c l d u F e k L M B EFit Fm Keep) as [M' Post].
    split; [exact M'|apply spost_gpost,Post].
Qed.
Print Assumptions fit_physical_expression.
End AguaLPhysicalExpressionFit.
