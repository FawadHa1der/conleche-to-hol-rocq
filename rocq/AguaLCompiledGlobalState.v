(** Actual GSet expression/store execution restores the shared compiler
    state. The only additional premise is physical global-cell separation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLGlobalCommand AguaLCompilerWF AguaLTable
  AguaLTableState AguaLTableGlobalUpdate AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLGlobalCommand AguaLCompilerWF AguaLTable
  AguaLTableState AguaLTableGlobalUpdate AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompiledGlobalState.
Definition globalRegion c d g := region (AguaLHeapView.AguaLHeapView.descriptor d (tGlobal (tab c) g)) 8.
Definition GlobalWriteSafe c t w l d g := GlobalRestSafe c t w l d g (globalRegion c d g) /\ LocalsSafe c d (globalRegion c d g).
Theorem compiled_global_store c t path p fuel w l d budget g e : CompilerState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.GSet g e)=true -> (tempsE e<=budget)%nat -> GlobalWriteSafe c t w l d g ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.GSet g e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.GSet g e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.GSet g e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.GSet g e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound [Rest LocalSafe]; pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  cbn [stmtWF] in WF; apply andb_true_iff in WF; destruct WF as [G EWF]; apply Nat.ltb_lt in G.
  pose proof (@evaluation_expr_pre c t w l d budget e 0 Eval EWF Bound) as Pre.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.GSet g e) l) as [[signal l']|err] eqn:Step.
  - pose proof Step as SourceStep; cbn [AguaL.step] in Step.
    destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Step; [|discriminate].
    inversion Step; subst signal l'; split; [reflexivity|].
    assert (Owned:exists old,load 8 (dmem d) (AguaLHeapView.AguaLHeapView.descriptor d (tGlobal (tab c) g))=Some old).
    { rewrite (table_projection (evaluation_table Eval)); exists (U (AguaL.globals (AguaL.heap l) g)); exact (table_globals (evaluation_table Eval) G). }
    pose proof (@compile_gset_correct c w l d path g e v budget E Pre Owned) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (global_result_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c)) (union (footprint (exprContext c) d e 0) (globalRegion c d g)) d u).
    { apply full_from_memory; [apply scratch_in_pool|exact Frame]. }
    assert (TableFree:~In R15 (pool c)) by (intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl)).
    assert (TempSafe:TableSafe c t w l d (footprint (exprContext c) d e 0)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold footprint; apply temp_mono; lia. }
    split; [|exact (@pool_steady c d u _ PoolFrame)].
    eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact PoolFrame|exact TableFree|exact SourceStep].
    eapply stack_after_heap_frame; [exact Stack| |apply sizes_setGlobal|reflexivity|exact PoolFrame| |exact Keep].
    + eapply table_global_update; [exact (evaluation_table Eval)|apply global_rest_union; [exact TempSafe|exact Rest]|exact Result].
    + apply local_safe_union; [|exact LocalSafe]; unfold footprint; apply locals_temp_safe; pose proof (evaluation_fit Eval); lia.
  - exact (@compile_gset_error c w l d path g e err budget p (AguaL.exec p fuel) Step Pre).
Qed.
Print Assumptions compiled_global_store.
End AguaLCompiledGlobalState.
