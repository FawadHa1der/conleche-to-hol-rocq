(** The exact While condition carries the head state to its true/false
    successor and preserves the actual fuel/caller registers. *)
From Stdlib Require Import Strings.String Bool.Bool.
From ConLeche Require Import X64BranchHoare X64ExitHoare AguaL AguaLTemps AguaLCompileCond AguaLCompileContext AguaLCompileStmt
  AguaLIfCommand AguaLWhileCommand AguaLCompilerWF AguaLMemoryState AguaLSteadyRegisters AguaLMemoryCondition.
Import X64BranchHoare X64ExitHoare AguaLTemps AguaLCompileCond AguaLCompileContext AguaLCompileStmt
  AguaLIfCommand AguaLWhileCommand AguaLCompilerWF AguaLMemoryState AguaLSteadyRegisters AguaLMemoryCondition.
Set Implicit Arguments.
Module AguaLMemoryLoopCondition.
Theorem memory_loop_condition c t path w l d budget condition body : MemoryState (loopHeadContext c body) t w l d budget ->
  condWF (localsCount c) t condition=true -> (tempsC condition<=budget)%nat ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (loopCondition c path condition body) (label c path "X"%string) (negb value)
      (fun u=>u=d) (fun u=>MemoryState (branchContext (loopHeadContext c body) condition value) t w l u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (loopCondition c path condition body) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof (@memory_condition (loopHeadContext c body) t (child path 3) w l d budget condition false
    (label c path "X"%string) State WF Bound) as Correct.
  destruct (AguaL.evalC condition l) as [value|err] eqn:Eval; [|exact Correct].
  replace (negb value) with (Bool.eqb value false) by (destruct value; reflexivity).
  eapply branch_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [_ [Memory Steady]]; split; [exact Memory|].
  eapply steady_context with (c:=loopHeadContext c body); [reflexivity|exact Steady].
Qed.
Print Assumptions memory_loop_condition.
End AguaLMemoryLoopCondition.
