(** Complete Scan8 source-step correspondence from actual statement WF and
    the shared stack/table state, with that state preserved on success. No
    separate operand, class-ROM, ownership, or range premise remains. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64Hoare X64Ownership X64ExitHoare AguaL AguaLCompileContext AguaLCompileStmt
  AguaLHeapView AguaLLocalState AguaLTableState AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLWFBulkInputs
  AguaLScanCode AguaLScanCommand AguaLScanRefinement.
Import ListNotations X64Words X64Hoare X64Ownership X64ExitHoare AguaLCompileContext AguaLCompileStmt
  AguaLHeapView AguaLLocalState AguaLTableState AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLWFBulkInputs
  AguaLScanCode AguaLScanCommand AguaLScanRefinement.
Set Implicit Arguments.
Module AguaLWFScan.
Lemma scan_step_heap p run l x s i e classes index endValue signal l' :
  AguaL.evalE i l=AguaL.Ok index -> AguaL.evalE e l=AguaL.Ok endValue ->
  AguaL.step p run (AguaL.Scan8 x s i e classes) l=AguaL.Ok (signal,l') -> AguaL.heap l'=AguaL.heap l.
Proof.
  intros I E Step; rewrite (@scan_step_evaluated p run l x s i e classes index endValue I E) in Step.
  destruct (_ && _)%bool; [inversion Step; reflexivity|discriminate].
Qed.
Theorem well_formed_scan c t path p run w l d budget x s i e classes : StackState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.Scan8 x s i e classes)=true ->
  match AguaL.step p run (AguaL.Scan8 x s i e classes) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun u=>u=d) (fun u=>StackState c t w l' u budget)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF; pose proof (stack_evaluation State) as Eval; pose proof (evaluation_table Eval) as Table.
  destruct (@scanWF_parts p (localsCount c) t x s i e classes WF) as [X [Source [I [E [Size ClassWF]]]]].
  destruct (@byteWF_inputs c t w l d s i e Table (evaluation_locals Eval) Source I E) as [index [endValue [IE [EE Inputs]]]].
  pose proof (@table_literal c t w l d classes Table ClassWF) as [_ Classes].
  assert (Fit:(8*Z.of_nat (localsCount c)<=wordModulus)%Z) by (pose proof (evaluation_fit Eval); lia).
  pose proof (@compile_scan_result c path p run w l x s i e classes d index endValue
    (evaluation_allocation Eval) IE EE Inputs Size Classes
    (@locals_owned c l d x (evaluation_locals Eval) X) (evaluation_locals Eval) (evaluation_cache Eval) X Fit) as Correct.
  destruct (AguaL.step p run (AguaL.Scan8 x s i e classes) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
  intros u [[Update [Locals Cache]] Keep]; eapply stack_after_local_update with (e:=AguaL.Const (W 0));
    [exact State|exact X|cbn [AguaLTemps.AguaLTemps.tempsE]; lia| |exact Update|exact Locals|exact Cache|exact Keep].
  eapply scan_step_heap; [exact IE|exact EE|exact Step].
Qed.
Print Assumptions well_formed_scan.
End AguaLWFScan.
