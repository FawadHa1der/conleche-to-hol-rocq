(** Complete Return instruction refinement for every expression-list length
    and every exact retDirect/stack selector, including all source failures.
    The postcondition is the concrete declared result ABI at returnLabel. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64BranchHoare X64JumpHoare X64ExitHoare AguaL AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsErrors AguaLReturnFallback AguaLReturnEmpty
  AguaLReturnInitial AguaLDirectReturnAll AguaLDirectReturnAllErrors.
Import ListNotations X64 X64Hoare X64BranchHoare X64JumpHoare X64ExitHoare AguaLGenErrorContract
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLArgsErrors AguaLReturnFallback AguaLReturnEmpty
  AguaLReturnInitial AguaLDirectReturnAll AguaLDirectReturnAllErrors.
Set Implicit Arguments.
Module AguaLReturnCommand.
Theorem compile_return_correct c w l d path es vs budget : AguaL.evalArgs es l=AguaL.Ok vs ->
  ReturnAllPre c w l d es budget -> Analysis (genContext c) l ->
  BranchTriple (compileS c path (AguaL.Return es)) (returnLabel c) true (fun t=>t=d) (fun t=>ReturnResult c d es vs t).
Proof.
  intros Eval P Analysis; destruct es as [|first es].
  - cbn [AguaL.evalArgs] in Eval; inversion Eval; subst vs; eapply compile_return_empty; exact (proj1 P).
  - destruct (retOk (allocation c) (first::es) (resultCount c)) eqn:Selected.
    + cbn [AguaL.evalArgs] in Eval; destruct (AguaL.evalE first l) as [v|err] eqn:Head; [|discriminate].
      cbn [AguaL.bind] in Eval; destruct (AguaL.evalArgs es l) as [values|err] eqn:Tail; [|discriminate].
      inversion Eval; subst vs; cbn [compileS]; rewrite (@retDirect_nonempty c first es (resultCount c) Selected).
      eapply triple_branch; [eapply directReturnCode_correct; [exact Selected|exact Head|exact Tail|exact P|exact Analysis]|apply jump_branch].
    + eapply compile_return_fallback; [apply retDirect_none,Selected|exact Eval|exact (proj1 P)].
Qed.
Theorem compile_return_error c w l d path es err budget : AguaL.evalArgs es l=AguaL.Error err ->
  ReturnAllPre c w l d es budget -> Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Return es)) "ca_error"%string (fun t=>t=d).
Proof.
  intros Error P Analysis; split; [eapply evalArgs_error_is_bounds; exact Error|].
  destruct es as [|first es]; [discriminate|].
  destruct (retOk (allocation c) (first::es) (resultCount c)) eqn:Selected.
  - cbn [compileS]; rewrite (@retDirect_nonempty c first es (resultCount c) Selected); apply exits_suffix;
      eapply directReturnCode_error; [exact Selected|exact Error|exact P|exact Analysis].
  - exact (proj2 (@compile_return_fallback_error c w l d path (first::es) err budget (@retDirect_none c (first::es) (resultCount c) Selected) Error (proj1 P))).
Qed.
Theorem compile_return_refines c w l d path es budget : ReturnAllPre c w l d es budget -> Analysis (genContext c) l ->
  match AguaL.evalArgs es l with
  | AguaL.Ok vs=>BranchTriple (compileS c path (AguaL.Return es)) (returnLabel c) true (fun t=>t=d) (fun t=>ReturnResult c d es vs t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Return es)) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros P Analysis; destruct (AguaL.evalArgs es l) as [vs|err] eqn:Eval.
  - eapply compile_return_correct; [exact Eval|exact P|exact Analysis].
  - eapply compile_return_error; [exact Eval|exact P|exact Analysis].
Qed.
Print Assumptions compile_return_refines.
End AguaLReturnCommand.
