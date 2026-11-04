(** Complete Scan8 execution restores the unified compiler state at the actual sequential successor context. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64Hoare X64Ownership X64ExitHoare AguaL AguaLCompileContext AguaLCompileStmt
  AguaLHeapView AguaLLocalState AguaLTableState AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLWFBulkInputs
  AguaLScanCode AguaLScanCommand AguaLScanRefinement AguaLWFScan AguaLBce AguaLLocalUpdate AguaLCompilerState AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64Hoare X64Ownership X64ExitHoare AguaLCompileContext AguaLCompileStmt
  AguaLHeapView AguaLLocalState AguaLTableState AguaLCompilerWF AguaLEvaluationState AguaLStackState AguaLWFBulkInputs
  AguaLScanCode AguaLScanCommand AguaLScanRefinement AguaLWFScan AguaLBce AguaLLocalUpdate AguaLCompilerState AguaLStableBases AguaLSteadyRegisters.
Set Implicit Arguments.
Module AguaLCompiledScanState.
Theorem compiled_scan c t path p fuel w l d budget x s i e classes : CompilerState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.Scan8 x s i e classes)=true ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.Scan8 x s i e classes) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\
      Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun u=>u=d) (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.Scan8 x s i e classes))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.Scan8 x s i e classes)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF; pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval; pose proof (evaluation_table Eval) as Table.
  destruct (@scanWF_parts p (localsCount c) t x s i e classes WF) as [X [Source [I [E [Size ClassWF]]]]].
  destruct (@byteWF_inputs c t w l d s i e Table (evaluation_locals Eval) Source I E) as [index [endValue [IE [EE Inputs]]]].
  pose proof (@table_literal c t w l d classes Table ClassWF) as [_ Classes].
  assert (Fit:(8*Z.of_nat (localsCount c)<=wordModulus)%Z) by (pose proof (evaluation_fit Eval); lia).
  pose proof (@compile_scan_result c path p (AguaL.exec p fuel) w l x s i e classes d index endValue
    (evaluation_allocation Eval) IE EE Inputs Size Classes
    (@locals_owned c l d x (evaluation_locals Eval) X) (evaluation_locals Eval) (evaluation_cache Eval) X Fit) as Correct.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.Scan8 x s i e classes) l) as [[signal l']|err] eqn:Step; [|exact Correct].
  destruct Correct as [Signal Correct]; rewrite Signal in Step; split; [exact Signal|].
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
  intros u [[Update [Locals Cache]] Keep]; split; [|eapply assignment_steady; [exact (evaluation_allocation Eval)|exact Update]].
  eapply compiler_post_state with (p:=p) (fuel:=fuel);
    [exact State| |exact (local_update_frame Update)| |exact Step].
  - eapply stack_after_local_update with (e:=AguaL.Const (W 0));
      [exact Stack|exact X|cbn [AguaLTemps.AguaLTemps.tempsE]; lia| |exact Update|exact Locals|exact Cache|exact Keep].
    eapply scan_step_heap; [exact IE|exact EE|exact Step].
  - intros [R|R]; [exact (@assignment_table_free c x R)|exact (@local_table_free c x (evaluation_allocation Eval) R)].
Qed.
Print Assumptions compiled_scan.
End AguaLCompiledScanState.
