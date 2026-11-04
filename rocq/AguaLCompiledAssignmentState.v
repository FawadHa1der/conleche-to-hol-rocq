(** Exact assignment execution restores the unified machine/source-analysis
    state at the actual sequential successor context. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Hoare X64Ownership X64ExitHoare AguaL AguaLTemps AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLAssignmentCommand AguaLAssignmentState AguaLLocalUpdate AguaLCompilerWF AguaLEvaluationState AguaLStackState
  AguaLWFSet AguaLCompilerState AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Hoare X64Ownership X64ExitHoare AguaLTemps AguaLBce AguaLCompileContext AguaLCompileStmt
  AguaLAssignmentCommand AguaLAssignmentState AguaLLocalUpdate AguaLCompilerWF AguaLEvaluationState AguaLStackState
  AguaLWFSet AguaLCompilerState AguaLStableBases AguaLSteadyRegisters.
Set Implicit Arguments.
Module AguaLCompiledAssignmentState.
Theorem compiled_assignment c t path p fuel w l d budget x e : CompilerState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.Assign x e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.Assign x e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.Assign x e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.Assign x e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Assign x e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound; pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [X WF]; apply Nat.ltb_lt in X.
  pose proof (@evaluation_assignment_pre c t w l d budget x e Eval (compiler_relative State) X WF Bound) as Pre.
  cbn [AguaL.step]; destruct (AguaL.evalE e l) as [value|err] eqn:E; cbn [AguaL.bind].
  - split; [reflexivity|].
    pose proof (@compile_assign_state c w l d path x e value budget E Pre
      (evaluation_allocation Eval) (evaluation_locals Eval) X) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [[Update [Locals Cache]] Keep]; split; [|eapply assignment_steady; [exact (evaluation_allocation Eval)|exact Update]].
    eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact (local_update_frame Update)| |cbn [AguaL.step]; rewrite E; reflexivity].
    + eapply stack_after_local_update with (e:=e); [exact Stack|exact X|exact Bound|reflexivity|exact Update|exact Locals|exact Cache|exact Keep].
    + intros [R|R]; [exact (@assignment_table_free c x R)|exact (@local_table_free c x (evaluation_allocation Eval) R)].
  - eapply (@compile_assign_error c w l d path x e err budget p (AguaL.exec p fuel));
      [cbn [AguaL.step]; rewrite E; reflexivity|exact Pre|exact (@compiler_analysis c t w l d budget State)].
Qed.
Print Assumptions compiled_assignment.
End AguaLCompiledAssignmentState.
