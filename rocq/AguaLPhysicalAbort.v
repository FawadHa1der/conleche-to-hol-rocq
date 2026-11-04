(** Actual abort lowering with protected physical error posts. Literal zero
    jumps to ca_error; other expressions move the computed value to RBX and
    jump to ca_abort. All expression failures retain the ca_error frame. *)
From Stdlib Require Import Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64BranchHoare X64BranchOwnership X64JumpHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLEvaluationState AguaLSimpleCommands
  AguaLFramedState AguaLPhysicalLayout AguaLPhysicalFrameFit AguaLPhysicalExpressionFit AguaLTemporaryFit AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64BranchHoare X64BranchOwnership X64JumpHoare
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLEvaluationState AguaLSimpleCommands
  AguaLFramedState AguaLPhysicalLayout AguaLPhysicalFrameFit AguaLPhysicalExpressionFit AguaLTemporaryFit AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalAbort.
Theorem physical_abort G c path l d F budget e : LayoutOk G -> FramedState G c l d F budget ->
  exprWF (localsCount c) (layoutTable G) e=true -> (tempsE e<=budget)%nat ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>BranchTriple (compileS c path (AguaL.Stop e)) (abortTarget e) true (fun u=>u=d)
      (fun u=>GPost G (frameTop d F) d u /\ if zeroStop e then value=W 0 else regs u RBX=value)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path (AguaL.Stop e)) "ca_error"%string true
      (fun u=>u=d) (GPost G (frameTop d F) d)
  end.
Proof.
  intros L Frame WF Bound; pose proof (framed_evaluation Frame) as Eval.
  pose proof (@evaluation_expr_pre c (layoutTable G) _ l d budget e 0 Eval WF Bound) as Pre.
  destruct (AguaL.evalE e l) as [value|err] eqn:Run.
  - pose proof (@compile_abort_correct c _ l e d value budget path Run Pre) as Correct.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (@branch_keeps _ _ _ _ _ d eq_refl Correct)].
    intros u [[Fm Value] Keep]; split; [|exact Value]; constructor.
    + apply (full_regs Fm); unfold abortRegisters,X64RegFrame.X64RegFrame.regUnion,X64RegFrame.X64RegFrame.oneReg,scratch; intuition discriminate.
    + eapply pres_of_frame; [exact Keep|exact Fm|]. unfold AguaLExprContract.AguaLExprContract.footprint.
      eapply fit_temporary_writable; [exact L|exact (framed_bounds Frame)|].
      eapply tmp_fit_subrange; [exact (framed_temps_fit Frame)|lia|exact Bound].
  - pose proof (@fit_physical_expression G c l d F budget e 0 L (framed_memory Frame) (framed_projection Frame)
      (framed_table Frame) (framed_bounds Frame) (framed_locals_fit Frame) (framed_temps_fit Frame)
      (evaluation_locals Eval) (evaluation_allocation Eval) (evaluation_cache Eval) WF Bound) as Correct.
    rewrite Run in Correct; destruct Correct as [Error Exit]; split; [exact Error|].
    rewrite compile_abort_factor; destruct (zeroStop e) eqn:Zero.
    + destruct e; cbn [zeroStop] in Zero; try discriminate; discriminate Run.
    + unfold abortBody; apply branch_taken_suffix; eapply branch_weaken; [intros u Eq; exact Eq| |exact Exit].
      intros u [_ Post]; exact Post.
Qed.
Print Assumptions physical_abort.
End AguaLPhysicalAbort.
