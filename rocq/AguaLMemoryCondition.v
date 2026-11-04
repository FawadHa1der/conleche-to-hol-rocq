(** Actual condition branches preserve the shared memory invariant and use
    the exact fact-map context for the selected successor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64BranchHoare X64ExitHoare AguaL AguaLTemps AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLConditionCommand AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLWriteSeparation AguaLCompiledConditionState AguaLMemoryState AguaLAddressLayout.
Import ListNotations X64BranchHoare X64ExitHoare AguaLTemps AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLConditionCommand AguaLCompilerWF AguaLStableBases AguaLSteadyRegisters AguaLWriteSeparation AguaLCompiledConditionState AguaLMemoryState AguaLAddressLayout.
Set Implicit Arguments.
Module AguaLMemoryCondition.
Theorem memory_condition c t path w l d budget condition pol target : MemoryState c t w l d budget ->
  condWF (localsCount c) t condition=true -> (tempsC condition<=budget)%nat ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (compileCondition c path condition pol target) target (Bool.eqb value pol)
      (fun u=>u=d) (fun u=>ConditionFrame c d condition u /\
        MemoryState (withFacts c (option_map (fun f=>condAll f condition value) (boundsFacts c))) t w l u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileCondition c path condition pol target) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof (@compiled_condition c t path w l d budget condition pol target (memory_compiler State) WF Bound) as Correct.
  destruct (AguaL.evalC condition l) as [value|err] eqn:Eval; [|exact Correct].
  eapply branch_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Frame Compiler]; pose proof (pool_steady Frame) as Bases.
  split; [exact Frame|split; [|exact Bases]]; constructor.
  - exact Compiler.
  - exact (memory_domain State).
  - apply write_separation_context; eapply write_separation_preserved;
      [exact (memory_separate State)|split; reflexivity|exact (steady_bases Bases)].
  - eapply address_layout_preserved; [exact (memory_layout State)|split; reflexivity|exact (steady_bases Bases)].
Qed.
Print Assumptions memory_condition.
End AguaLMemoryCondition.
