(** Total compileE correspondence from the actual WF gate and one shared
    state invariant, with that invariant restored on every successful result.
    Source errors still reach the real ca_error label. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64Hoare X64Frames X64Ownership X64ExitHoare AguaL AguaLTemps AguaLCompileExpr
  AguaLCompileContext AguaLExprContract AguaLExprRefinement AguaLCompilerWF AguaLEvaluationState AguaLEvaluationFrame.
Import X64Hoare X64Frames X64Ownership X64ExitHoare AguaLTemps AguaLCompileExpr
  AguaLCompileContext AguaLExprContract AguaLExprRefinement AguaLCompilerWF AguaLEvaluationState AguaLEvaluationFrame.
Set Implicit Arguments.
Module AguaLWFEvaluation.
Theorem well_formed_evaluation c t w l d budget e k : EvaluationState c t w l d budget ->
  exprWF (localsCount c) t e=true -> (k+tempsE e<=budget)%nat ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>Triple (compileE (exprContext c) e k) (fun u=>u=d)
      (fun u=>ValueFrame (footprint (exprContext c) d e k) d u value /\ EvaluationState c t w l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileE (exprContext c) e k) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof (@evaluation_expr_pre c t w l d budget e k State WF Bound) as Pre.
  pose proof (@compileE_refines (exprContext c) w l e k budget d Pre) as Correct.
  destruct (AguaL.evalE e l) as [value|err]; [|exact Correct].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
  intros u [Value Keep]; split; [exact Value|eapply evaluation_expression_frame; [exact State|exact Bound|exact (value_frame Value)|exact Keep]].
Qed.
Print Assumptions well_formed_evaluation.
End AguaLWFEvaluation.
