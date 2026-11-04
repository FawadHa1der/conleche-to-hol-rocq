(** All exact Assign selectors refine the source step and restore the shared
    stack/table state. Bounds-analysis validity is explicit for optimized
    omitted checks and is handled by the separate flow-preservation layer. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Hoare X64Ownership X64ExitHoare AguaL AguaLTemps AguaLCompileContext AguaLCompileStmt
  AguaLGenErrorContract AguaLAssignmentCommand AguaLAssignmentState AguaLCompilerWF AguaLEvaluationState
  AguaLStackState AguaLWFPool AguaLWFSet.
Import ListNotations X64Hoare X64Ownership X64ExitHoare AguaLTemps AguaLCompileContext AguaLCompileStmt
  AguaLGenErrorContract AguaLAssignmentCommand AguaLAssignmentState AguaLCompilerWF AguaLEvaluationState
  AguaLStackState AguaLWFPool AguaLWFSet.
Set Implicit Arguments.
Module AguaLWFAssignment.
Theorem well_formed_assignment c t path p run w l d budget x e : StackState c t w l d budget ->
  RelativeTable t w d -> Analysis (genContext c) l ->
  stmtWF p (localsCount c) t (AguaL.Assign x e)=true -> (tempsE e<=budget)%nat ->
  match AguaL.step p run (AguaL.Assign x e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Assign x e)) (fun u=>u=d) (fun u=>StackState c t w l' u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Assign x e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State Rel Analysis WF Bound; pose proof (stack_evaluation State) as Eval.
  cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [X WF]; apply Nat.ltb_lt in X.
  pose proof (@evaluation_assignment_pre c t w l d budget x e Eval Rel X WF Bound) as Pre.
  pose proof (@compile_assign_error c w l d path x e) as Error.
  cbn [AguaL.step]; destruct (AguaL.evalE e l) as [value|err] eqn:E; cbn [AguaL.bind].
  - split; [reflexivity|].
    pose proof (@compile_assign_state c w l d path x e value budget E Pre
      (evaluation_allocation Eval) (evaluation_locals Eval) X) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [[Update [Locals Cache]] Keep]; eapply stack_after_local_update with (e:=e);
      [exact State|exact X|exact Bound|reflexivity|exact Update|exact Locals|exact Cache|exact Keep].
  - apply (@Error err budget p run); [cbn [AguaL.step]; rewrite E; reflexivity|exact Pre|exact Analysis].
Qed.
Print Assumptions well_formed_assignment.
End AguaLWFAssignment.
