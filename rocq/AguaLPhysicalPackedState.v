(** Full physical St32T refinement, with the exact optimized/fallback
    paths, restored source/machine state, and protected success/error posts. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLEvalStore AguaLWordCommand AguaLPackedCommand AguaLCompilerWF AguaLWFTierStoreInputs
  AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLEvalStore AguaLWordCommand AguaLPackedCommand AguaLCompilerWF AguaLWFTierStoreInputs
  AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
From ConLeche Require Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalMemoryState AguaLPhysicalArrayWrites AguaLPhysicalStoreRegions AguaLPhysicalArrayRegions
  AguaLPhysicalMemoryPost AguaLPhysicalCommandPost AguaLPhysicalPoolFit AguaLPhysicalExpressionFit X64FullExit X64FrameExit X64BranchHoare
  AguaLStatementPost AguaLFlowState AguaLLocalState AguaLAllocationFacts AguaLTier AguaLTable AguaLTableFacts AguaLMemoryTierStores AguaLPackedErrorFrames AguaLCompiledPackedState.
Import AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalFrameFit AguaLPhysicalMemoryState AguaLPhysicalArrayWrites AguaLPhysicalStoreRegions AguaLPhysicalArrayRegions
  AguaLPhysicalMemoryPost AguaLPhysicalCommandPost AguaLPhysicalPoolFit AguaLPhysicalExpressionFit X64FullExit X64FrameExit X64BranchHoare
  AguaLStatementPost AguaLFlowState AguaLLocalState AguaLAllocationFacts AguaLTier AguaLTable AguaLTableFacts AguaLMemoryTierStores AguaLPackedErrorFrames AguaLCompiledPackedState.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPhysicalPackedState.
Theorem physical_st32t_state G c path p fuel l d F budget a tier i e : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F ->
  LocalsFit c -> TmpFit (localsCount c) F 0 budget -> SlotFit c F ->
  LocalsAt c l d -> AllocationGood c -> CachedTier (exprContext c) l d -> FlowState c l ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.St32T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St32T a tier i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St32T a tier i e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St32T a tier i e))) (layoutTable G) (layoutWorld G) l' u budget /\
        MemRel G (AguaL.heap l') (dmem u) /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path (AguaL.St32T a tier i e)) "ca_error"%string true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Proof.
  intros L M Ttable Rtable Bounds Local Fit Slots Loc Alloc Cache Flow WF Bound.
  pose proof (@fit_compiler_state G c l d F budget L M Ttable Rtable Bounds Local Fit Slots Loc Alloc Cache Flow) as State.
  assert (Domains:forall value,AguaL.evalE tier l=AguaL.Ok value -> dom64 (layoutTable G) (AguaL.tierA a value)=true).
  { intros value E; pose proof WF as Parts; cbn [stmtWF] in Parts; rewrite !andb_true_iff in Parts; destruct Parts as [[[[Dom _] _] _] _].
    eapply tier32_evaluated_domain; [exact Dom|exact E]. }
  assert (WriteSafe:forall value,AguaL.evalE tier l=AguaL.Ok value -> forall j,
    U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value))) ->
    PackedWriteSafe c (layoutTable G) (layoutWorld G) l d a value j).
  { intros value E j J; eapply physical_packed_write_safe; eauto. }
  pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  destruct (@evaluation_packed_pre c (layoutTable G) p (layoutWorld G) l d budget a tier i e Eval WF Bound) as [value [T Pre]].
  pose proof (Domains value T) as Dom.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St32T a tier i e) l) as [[signal l']|err] eqn:Step.
  - pose proof Step as SourceStep; cbn [AguaL.step] in Step; rewrite T in Step; cbn [AguaL.bind] in Step.
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [|discriminate].
    destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Step; [|discriminate].
    destruct (U j/2 <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value)))) eqn:InBounds; [|discriminate].
    apply Z.ltb_lt in InBounds; assert (PackedBound:U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value)))) by
      (pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia); inversion Step; subst signal l'; split; [reflexivity|].
    destruct (WriteSafe value T j PackedBound) as [Own [Rest LocalSafe]].
    pose proof (@compile_st32t_correct c (layoutWorld G) l d path a tier i e value j v budget T I E PackedBound Pre Own) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (packed_result_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c)) (union (pairRegion c d i e) (packedRegion (layoutWorld G) a value j)) d u).
    { apply full_from_memory; [apply scratch_in_pool|exact Frame]. }
    assert (TableFree:~In R15 (pool c)) by (intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl)).
    assert (TempSafe:TableSafe c (layoutTable G) (layoutWorld G) l d (pairRegion c d i e)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold pairRegion,footprint; apply temp_mono; lia. }
    assert (NewState:CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St32T a tier i e)))
      (layoutTable G) (layoutWorld G) (AguaL.setHeap l (AguaL.set32 (AguaL.heap l) (AguaL.tierA a value) j v)) u budget).
    { eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact PoolFrame|exact TableFree|exact SourceStep].
    eapply stack_after_heap_frame; [exact Stack| |apply sizes_set32|reflexivity|exact PoolFrame| |exact Keep].
    + eapply table_word_update; [exact (evaluation_table Eval)|apply word_rest_union; [exact TempSafe|exact Rest]|
        exact PoolFrame|exact TableFree|apply set32_heap_update|exact (packed_result_array Result)].
    + apply local_safe_union; [|exact LocalSafe]. unfold pairRegion,footprint; apply locals_temp_safe.
      pose proof (evaluation_fit Eval); change (8*Z.of_nat (localsCount c+0+tempsE (pairExpr i e))<=wordModulus); lia.
    }
    assert (Post:SPost G F d u).
    { eapply pool_writable_spost; [exact PoolFrame|exact Keep|]. intros q [Temp|Cell].
      - unfold pairRegion,footprint in Temp; eapply fit_temporary_writable; [exact L|exact Bounds| |exact Temp].
        eapply tmp_fit_subrange; [exact Fit|lia|exact Bound].
      - eapply array_addresses_writable with (p:=pos64 (layoutTable G) (AguaL.tierA a value));
          [exact (proj2 (@table_pos64_bounds (layoutTable G) (AguaL.tierA a value) Dom))| |exact Cell].
        eapply physical_packed_store_addresses; [exact L|exact M|exact Dom|exact PackedBound]. }
    split; [exact NewState|split; [|exact Post]].
    eapply physical_statement_post; [exact L|exact M|exact Bounds|apply sizes_set32|
      exact (evaluation_table (stack_evaluation (compiler_stack NewState)))|exact Rtable|exact Post].
  - destruct (@compile_st32t_error_frame c (layoutWorld G) l d path a tier i e value budget p (AguaL.exec p fuel) err T Step Pre) as [Error Exit].
    split; [exact Error|]. eapply branch_weaken; [intros u Eq; exact Eq| |exact (frame_exits_keeps Exit)].
    intros u [Fm Keep]; destruct (@fit_expression_post G c l d u F (pairExpr i e) 0 L M Bounds
      (@tmp_fit_subrange (localsCount c) F 0 budget 0 (tempsE (pairExpr i e)) Fit ltac:(lia) Bound) Fm Keep) as [M' Post].
    split; [exact M'|apply spost_gpost,Post].
Qed.
Print Assumptions physical_st32t_state.
End AguaLPhysicalPackedState.
