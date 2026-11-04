(** The recursive data-command theorem discharges the concrete While body
    contract. Its source success restores the exact loop-head invariant;
    expression/copy failures take the emitted ca_error path. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64Hoare X64ExitHoare AguaL AguaLBce AguaLActualTemps AguaLCompileCond AguaLCompileContext AguaLCompileStmt
  AguaLIfCommand AguaLWhileCommand AguaLCompilerWF AguaLMemoryState AguaLMemoryContext AguaLSteadyRegisters AguaLNormalStatement
  AguaLDataStatements AguaLDataCompiler AguaLMemoryLoopContext.
Import X64Hoare X64ExitHoare AguaLBce AguaLActualTemps AguaLCompileCond AguaLCompileContext AguaLCompileStmt
  AguaLIfCommand AguaLWhileCommand AguaLCompilerWF AguaLMemoryState AguaLMemoryContext AguaLSteadyRegisters AguaLNormalStatement
  AguaLDataStatements AguaLDataCompiler AguaLMemoryLoopContext.
Set Implicit Arguments.
Module AguaLDataLoopBody.
Theorem data_loop_body c t path p w l d mid budget condition body : DataStatement body ->
  MemoryState (loopHeadContext c body) t w l d budget ->
  MemoryState (branchContext (loopHeadContext c body) condition true) t w l mid budget ->
  stmtWF p (localsCount c) t body=true -> (tempsS (allocation c) (resultCount c) body<=budget)%nat ->
  match AguaL.step p (AguaL.exec p 0) body l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (loopBody c path condition body) (fun u=>u=mid)
      (fun u=>MemoryState (loopHeadContext c body) t w l' u budget /\ Steady c mid u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (loopBody c path condition body) "ca_error"%string (fun u=>u=mid)
  end.
Proof.
  intros Data Head Branch WF Bound.
  pose proof (@memory_loop_body c t path w l mid budget condition body Branch) as Body.
  pose proof (@data_statement_refines body Data (loopBodyContext c path condition body) t (child path 6) p 0 w l mid budget Body WF Bound) as Correct.
  unfold NormalRefines in Correct; destruct (AguaL.step p (AguaL.exec p 0) body l) as [[signal l']|err] eqn:Run; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [State Steady]; split.
  - eapply memory_loop_backedge; [exact Head|exact State|exact Run].
  - eapply steady_context with (c:=loopBodyContext c path condition body); [reflexivity|exact Steady].
Qed.
Print Assumptions data_loop_body.
End AguaLDataLoopBody.
