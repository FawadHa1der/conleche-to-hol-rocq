(** Complete physical St8 command refinement: successful stores restore
    full CompilerState/MemRel and SPost; every failure has actual ca_error
    with GPost and unchanged source heap representation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLHeapView AguaLEvalStore AguaLStoreSuffix AguaLByteCommand
  AguaLCompilerWF AguaLWFStoreInputs AguaLTableState AguaLTableByteUpdate AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLHeapView AguaLEvalStore AguaLStoreSuffix AguaLByteCommand
  AguaLCompilerWF AguaLWFStoreInputs AguaLTableState AguaLTableByteUpdate AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
From ConLeche Require Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalMemoryState AguaLPhysicalArrayWrites AguaLPhysicalStoreRegions AguaLPhysicalArrayRegions
  AguaLPhysicalMemoryPost AguaLPhysicalCommandPost AguaLPhysicalExpressionFit AguaLByteErrorFrames X64FrameExit X64BranchHoare
  AguaLStatementPost AguaLFlowState AguaLLocalState AguaLAllocationFacts AguaLTier AguaLTable.
Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalMemoryState AguaLPhysicalArrayWrites AguaLPhysicalStoreRegions AguaLPhysicalArrayRegions
  AguaLPhysicalMemoryPost AguaLPhysicalCommandPost AguaLPhysicalExpressionFit AguaLByteErrorFrames X64FrameExit X64BranchHoare
  AguaLStatementPost AguaLFlowState AguaLLocalState AguaLAllocationFacts AguaLTier AguaLTable.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPhysicalByteState.
Theorem physical_st8_state G c path p fuel l d F budget a i e : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St8 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St8 a i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St8 a i e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St8 a i e))) (layoutTable G) (layoutWorld G) l' u budget /\
        MemRel G (AguaL.heap l') (dmem u) /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path (AguaL.St8 a i e)) "ca_error"%string true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M T R Bounds Local Fit Slots Loc Alloc Cache Flow WF Bound.
  pose proof (@fit_compiler_state G c l d F budget L M T R Bounds Local Fit Slots Loc Alloc Cache Flow) as State.
  assert (Dom:dom8 (layoutTable G) a=true).
  { cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; exact (proj1 (proj1 WF)). }
  assert (WriteSafe:forall j,U j<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)) ->
    AguaLCompiledByteState.AguaLCompiledByteState.ByteWriteSafe c (layoutTable G) (layoutWorld G) l d a j).
  { intros j J; eapply physical_byte_write_safe; eauto. }
  pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  pose proof (@evaluation_byte_pre c (layoutTable G) p (layoutWorld G) l d budget a i e Eval WF Bound) as Pre.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St8 a i e) l) as [[signal l']|err] eqn:Step.
  - pose proof Step as SourceStep; cbn [AguaL.step] in Step.
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [|discriminate].
    destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Step; [|discriminate].
    unfold AguaL.bound in Step; destruct (U j <? Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))) eqn:InBounds; [|discriminate].
    apply Z.ltb_lt in InBounds; inversion Step; subst signal l'; split; [reflexivity|].
    destruct (WriteSafe j InBounds) as [Own [Rest LocalSafe]].
    pose proof (@compile_st8_correct c (layoutWorld G) l d path a i e j v budget I E InBounds Pre Own) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (byte_result_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c)) (union (pairRegion c d i e) (region (targetWord ByteStore (byteBase (layoutWorld G) a) j) 1)) d u)
      by (apply full_from_memory; [apply scratch_in_pool|exact Frame]).
    assert (TempSafe:TableSafe c (layoutTable G) (layoutWorld G) l d (pairRegion c d i e)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold pairRegion,footprint; apply temp_mono; lia. }
    assert (NewState:CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St8 a i e)))
      (layoutTable G) (layoutWorld G) (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a j v)) u budget).
    { eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact PoolFrame| |exact SourceStep].
    + eapply stack_after_heap_frame; [exact Stack| |apply sizes_set8|reflexivity|exact PoolFrame| |exact Keep].
      * eapply table_byte_update; [exact (evaluation_table Eval)|apply byte_rest_union; [exact TempSafe|exact Rest]|exact Frame|exact (byte_result_array Result)].
      * apply local_safe_union; [|exact LocalSafe]. unfold pairRegion,footprint; apply locals_temp_safe.
        pose proof (evaluation_fit Eval); change (8*Z.of_nat (localsCount c+0+tempsE (pairExpr i e))<=wordModulus); lia.
    + intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl). }
    assert (Post:SPost G F d u).
    { eapply pool_writable_spost; [exact PoolFrame|exact Keep|]. intros q [Temp|Cell].
      - unfold pairRegion,footprint in Temp; eapply fit_temporary_writable; [exact L|exact Bounds| |exact Temp].
        eapply tmp_fit_subrange; [exact Fit|lia|exact Bound].
      - eapply array_addresses_writable with (p:=pos8 (layoutTable G) a); [pose proof (@AguaLTableFacts.AguaLTableFacts.table_pos8_bounds (layoutTable G) a Dom); lia| |exact Cell].
        eapply physical_byte_store_addresses; [exact L|exact M|exact Dom|exact InBounds]. }
    split; [exact NewState|split; [|exact Post]].
    eapply physical_statement_post; [exact L|exact M|exact Bounds|apply sizes_set8|
      exact (evaluation_table (stack_evaluation (compiler_stack NewState)))|exact R|exact Post].
  - destruct (@compile_st8_error_frame c (layoutWorld G) l d path a i e budget p (AguaL.exec p fuel) err Step Pre) as [Error Exit].
    split; [exact Error|]. eapply branch_weaken; [intros u Eq; exact Eq| |exact (frame_exits_keeps Exit)].
    intros u [Fm Keep]; destruct (@fit_expression_post G c l d u F (pairExpr i e) 0 L M Bounds
      (@tmp_fit_subrange (localsCount c) F 0 budget 0 (tempsE (pairExpr i e)) Fit ltac:(lia) Bound) Fm Keep) as [M' Post].
    split; [exact M'|apply spost_gpost,Post].
Qed.
Print Assumptions physical_st8_state.
End AguaLPhysicalByteState.
