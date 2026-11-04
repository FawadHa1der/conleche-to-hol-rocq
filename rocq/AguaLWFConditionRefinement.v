(** Exact short-circuit condition execution from WF and shared state, with
    real branch/error destinations and preserved continuation state. *)
From Stdlib Require Import Strings.String Bool.Bool micromega.Lia.
From ConLeche Require Import X64FullFrame X64BranchHoare X64BranchOwnership X64ExitHoare AguaL AguaLTemps
  AguaLCompileContext AguaLCompileStmt AguaLCondContract AguaLConditionCommand AguaLGenErrorContract
  AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLWFPool AguaLWFCondition AguaLPoolStateFrame.
Import X64FullFrame X64BranchHoare X64BranchOwnership X64ExitHoare AguaLTemps
  AguaLCompileContext AguaLCompileStmt AguaLCondContract AguaLConditionCommand AguaLGenErrorContract
  AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLWFPool AguaLWFCondition AguaLPoolStateFrame.
Set Implicit Arguments.
Module AguaLWFConditionRefinement.
Theorem well_formed_condition c t path w l d budget condition pol target : StackState c t w l d budget ->
  RelativeTable t w d -> Analysis (genContext c) l ->
  condWF (localsCount c) t condition=true -> (tempsC condition<=budget)%nat ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (compileCondition c path condition pol target) target (Bool.eqb value pol)
      (fun u=>u=d) (fun u=>ConditionFrame c d condition u /\ StackState c t w l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileCondition c path condition pol target) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State Rel Analysis WF Bound; pose proof (@evaluation_condition_pre c t w l d budget condition
    (stack_evaluation State) Rel WF Bound) as Pre.
  destruct (AguaL.evalC condition l) as [value|err] eqn:Eval.
  - pose proof (@compileCondition_correct c w l d path condition value pol target budget Eval Pre) as Correct.
    eapply branch_weaken; [intros u Eq; exact Eq| |exact (@branch_keeps _ _ _ _ _ d eq_refl Correct)].
    intros u [Frame Keep]; split; [exact Frame|]. eapply stack_pool_frame; [exact State| |exact Keep].
    eapply full_weaken; [intros r R; exact R| |exact Frame]; unfold regionOf; apply temp_mono; lia.
  - exact (@compileCondition_error c w l d path condition err pol target budget Eval Pre Analysis).
Qed.
Print Assumptions well_formed_condition.
End AguaLWFConditionRefinement.
