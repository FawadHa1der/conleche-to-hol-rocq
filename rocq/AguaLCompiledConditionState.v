(** A concrete condition branch restores the unified compiler state with
    the exact true/false fact-map update used by the selected successor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64 X64BranchHoare X64ExitHoare AguaL AguaLTemps AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLConditionCommand AguaLCommandRegisters AguaLCompilerWF AguaLWFConditionRefinement AguaLCompilerState.
Import ListNotations X64 X64BranchHoare X64ExitHoare AguaLTemps AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLConditionCommand AguaLCommandRegisters AguaLCompilerWF AguaLWFConditionRefinement AguaLCompilerState.
Set Implicit Arguments.
Module AguaLCompiledConditionState.
Theorem compiled_condition c t path w l d budget condition pol target : CompilerState c t w l d budget ->
  condWF (localsCount c) t condition=true -> (tempsC condition<=budget)%nat ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (compileCondition c path condition pol target) target (Bool.eqb value pol)
      (fun u=>u=d) (fun u=>ConditionFrame c d condition u /\
        CompilerState (withFacts c (option_map (fun f=>condAll f condition value) (boundsFacts c))) t w l u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileCondition c path condition pol target) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof (@well_formed_condition c t path w l d budget condition pol target
    (compiler_stack State) (compiler_relative State) (@compiler_analysis c t w l d budget State) WF Bound) as Correct.
  destruct (AguaL.evalC condition l) as [value|err] eqn:Eval; [|exact Correct].
  eapply branch_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Frame Stack]; split; [exact Frame|]. eapply compiler_branch_state;
    [exact State|exact Stack|exact Frame| |exact Eval].
  intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl).
Qed.
Print Assumptions compiled_condition.
End AguaLCompiledConditionState.
