(** Exact condition lowering transports the complete physical invariant to
    the chosen branch context, including actual forward-analysis facts. *)
From Stdlib Require Import Strings.String Bool.Bool.
From ConLeche Require Import X64BranchHoare AguaL AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLCompilerWF
  AguaLEvaluationState AguaLCompilerState AguaLStateContext AguaLFlowState AguaLIfCommand AguaLFramedState AguaLStatementPost
  AguaLPhysicalLayout AguaLPhysicalRelative AguaLPhysicalConditionFit AguaLConditionCommand.
Import X64BranchHoare AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLCompilerWF
  AguaLEvaluationState AguaLCompilerState AguaLStateContext AguaLFlowState AguaLIfCommand AguaLFramedState AguaLStatementPost
  AguaLPhysicalLayout AguaLPhysicalRelative AguaLPhysicalConditionFit AguaLConditionCommand.
Set Implicit Arguments.
Module AguaLFramedConditionRegisters.
Theorem framed_condition_registers G c path l d F budget condition pol target : LayoutOk G -> FramedState G c l d F budget ->
  condWF (localsCount c) (layoutTable G) condition=true -> (tempsC condition<=budget)%nat ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (compileCondition c path condition pol target) target (Bool.eqb value pol) (fun u=>u=d)
      (fun u=>ConditionFrame c d condition u /\ FramedState G (branchContext c condition value) l u F budget /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileCondition c path condition pol target) "ca_error"%string true
      (fun u=>u=d) (fun u=>GPost G (frameTop d F) d u)
  end.
Proof.
  intros L State WF Bound; pose proof (@fit_physical_condition G c path l d F budget condition pol target L
    (framed_memory State) (framed_projection State) (framed_table State) (framed_bounds State)
    (framed_locals_fit State) (framed_temps_fit State) (framed_slots_fit State)
    (evaluation_locals (framed_evaluation State)) (evaluation_allocation (framed_evaluation State))
    (evaluation_cache (framed_evaluation State)) (compiler_flow (framed_compiler State)) WF Bound) as Correct.
  destruct (AguaL.evalC condition l) as [value|err] eqn:Run.
  - eapply branch_weaken; [intros u Eq; exact Eq| |exact Correct].
    intros u [Fm [Memory [Post Stack]]]; split; [exact Fm|]; split; [|exact Post].
    eapply framed_after with (c:=c) (l:=l) (d:=d); [repeat split; reflexivity|exact State| |exact Memory|exact Post].
    constructor; [apply state_withFacts,Stack|apply physical_relative_table; [exact L|rewrite (sp_table Post); exact (framed_table State)]|].
    eapply flow_branch; [exact (compiler_flow (framed_compiler State))|exact Run].
  - destruct Correct as [Error Exit]; split; [exact Error|]. eapply branch_weaken; [intros u Eq; exact Eq| |exact Exit].
    intros u [_ Post]; exact Post.
Qed.
Print Assumptions framed_condition_registers.
End AguaLFramedConditionRegisters.
