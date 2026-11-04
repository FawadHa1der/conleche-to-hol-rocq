(** Complete physical St64 correspondence for all optimized selectors and
    fallback: full continuation state and protected caller memory on every
    success and bounds/error path. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLEvalStore AguaLWordCommand AguaLCompilerWF AguaLWFStoreInputs
  AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLEvalStore AguaLWordCommand AguaLCompilerWF AguaLWFStoreInputs
  AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
From ConLeche Require Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalMemoryState AguaLPhysicalArrayWrites AguaLPhysicalStoreRegions AguaLPhysicalArrayRegions
  AguaLPhysicalMemoryPost AguaLPhysicalCommandPost AguaLPhysicalPoolFit AguaLWordErrorFrames X64FullExit X64BranchHoare
  AguaLStatementPost AguaLFlowState AguaLLocalState AguaLAllocationFacts AguaLTier AguaLTable AguaLCompiledWordState.
Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalMemoryState AguaLPhysicalArrayWrites AguaLPhysicalStoreRegions AguaLPhysicalArrayRegions
  AguaLPhysicalMemoryPost AguaLPhysicalCommandPost AguaLPhysicalPoolFit AguaLWordErrorFrames X64FullExit X64BranchHoare
  AguaLStatementPost AguaLFlowState AguaLLocalState AguaLAllocationFacts AguaLTier AguaLTable AguaLCompiledWordState.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPhysicalWordState.
Theorem physical_st64_state G c path p fuel l d F budget a i e : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St64 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St64 a i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St64 a i e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St64 a i e))) (layoutTable G) (layoutWorld G) l' u budget /\
        MemRel G (AguaL.heap l') (dmem u) /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path (AguaL.St64 a i e)) "ca_error"%string true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T Rtable Bounds Local Fit Slots Loc Alloc Cache Flow WF Bound.
  pose proof (@fit_compiler_state G c l d F budget L M T Rtable Bounds Local Fit Slots Loc Alloc Cache Flow) as State.
  assert (Dom:dom64 (layoutTable G) (AguaL.tier0 a)=true).
  { cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; exact (proj1 (proj1 WF)). }
  assert (WriteSafe:forall j,U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a))) ->
    WordWriteSafe c (layoutTable G) (layoutWorld G) l d a j).
  { intros j J; eapply physical_word_write_safe; eauto. }
  pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  pose proof (@evaluation_word_pre c (layoutTable G) p (layoutWorld G) l d budget a i e Eval (compiler_relative State) WF Bound) as Pre.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St64 a i e) l) as [[signal l']|err] eqn:Step.
  - pose proof Step as SourceStep; cbn [AguaL.step] in Step.
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [|discriminate].
    destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Step; [|discriminate].
    unfold AguaL.bound in Step; destruct (U j <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))) eqn:InBounds; [|discriminate].
    apply Z.ltb_lt in InBounds; inversion Step; subst signal l'; split; [reflexivity|].
    destruct (WriteSafe j InBounds) as [Own [Rest LocalSafe]].
    pose proof (@compile_st64_correct c (layoutWorld G) l d path a i e j v budget I E InBounds Pre Own) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (word_result_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c)) (union (pairRegion c d i e) (wordRegion (layoutWorld G) a j)) d u).
    { eapply full_weaken with (A:=wordRegisters c); [intros r [R|R]; [exact R|apply scratch_in_pool,R]|intros q Q; exact Q|exact Frame]. }
    assert (TableFree:~In R15 (pool c)) by (intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl)).
    assert (TempSafe:TableSafe c (layoutTable G) (layoutWorld G) l d (pairRegion c d i e)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold pairRegion,footprint; apply temp_mono; lia. }
    assert (NewState:CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St64 a i e)))
      (layoutTable G) (layoutWorld G) (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) (AguaL.tier0 a) j v)) u budget).
    { eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact PoolFrame|exact TableFree|exact SourceStep].
    eapply stack_after_heap_frame; [exact Stack| |apply sizes_set64|reflexivity|exact PoolFrame| |exact Keep].
    + eapply table_word_update; [exact (evaluation_table Eval)|apply word_rest_union; [exact TempSafe|exact Rest]|
        exact PoolFrame|exact TableFree|apply set64_heap_update|exact (word_result_array Result)].
    + apply local_safe_union; [|exact LocalSafe]. unfold pairRegion,footprint; apply locals_temp_safe.
      pose proof (evaluation_fit Eval); change (8*Z.of_nat (localsCount c+0+tempsE (pairExpr i e))<=wordModulus); lia.
    }
    assert (Post:SPost G F d u).
    { eapply pool_writable_spost; [exact PoolFrame|exact Keep|]. intros q [Temp|Cell].
      - unfold pairRegion,footprint in Temp; eapply fit_temporary_writable; [exact L|exact Bounds| |exact Temp].
        eapply tmp_fit_subrange; [exact Fit|lia|exact Bound].
      - eapply array_addresses_writable with (p:=pos64 (layoutTable G) (AguaL.tier0 a));
          [exact (proj2 (@AguaLTableFacts.AguaLTableFacts.table_pos64_bounds (layoutTable G) (AguaL.tier0 a) Dom))| |exact Cell].
        eapply physical_word_store_addresses; [exact L|exact M|exact Dom|exact InBounds]. }
    split; [exact NewState|split; [|exact Post]].
    eapply physical_statement_post; [exact L|exact M|exact Bounds|apply sizes_set64|
      exact (evaluation_table (stack_evaluation (compiler_stack NewState)))|exact Rtable|exact Post].
  - destruct (@compile_st64_error_frame c (layoutWorld G) l d path a i e budget p (AguaL.exec p fuel) err Step Pre
      (@compiler_analysis c (layoutTable G) (layoutWorld G) l d budget State)) as [Error Exit].
    split; [exact Error|]. eapply branch_weaken; [intros u Eq; exact Eq| |exact (full_exits_keeps Exit)].
    intros u [Fm Keep]; destruct (@fit_pool_post G c (AguaL.heap l) d u F 0 (tempsE (pairExpr i e)) L M Bounds
      (@tmp_fit_subrange (localsCount c) F 0 budget 0 (tempsE (pairExpr i e)) Fit ltac:(lia) Bound) Fm Keep) as [M' Post].
    split; [exact M'|apply spost_gpost,Post].
Qed.
Print Assumptions physical_st64_state.
End AguaLPhysicalWordState.
