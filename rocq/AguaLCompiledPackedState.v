(** Complete St32T source-step correspondence, including constant, cached and computed
    tier selectors, restores the shared CompilerState.
    Writable-cell separation remains an explicit physical heap invariant. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLEvalStore AguaLWordCommand AguaLPackedCommand AguaLCompilerWF AguaLWFTierStoreInputs
  AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLEvalStore AguaLWordCommand AguaLPackedCommand AguaLCompilerWF AguaLWFTierStoreInputs
  AguaLTableState AguaLTableWordUpdate AguaLHeapUpdateDomains AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompiledPackedState.
Definition PackedWriteSafe c t w l d a value j := PackedSeparated c w d a value j /\
  WordRestSafe c t w l d (AguaL.tierA a value) (packedRegion w a value j) /\ LocalsSafe c d (packedRegion w a value j).
Theorem compiled_packed_store c t path p fuel w l d budget a tier i e : CompilerState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St32T a tier i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  (forall value,AguaL.evalE tier l=AguaL.Ok value -> forall j,U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value))) -> PackedWriteSafe c t w l d a value j) ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St32T a tier i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St32T a tier i e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St32T a tier i e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St32T a tier i e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound WriteSafe; pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  destruct (@evaluation_packed_pre c t p w l d budget a tier i e Eval WF Bound) as [value [T Pre]].
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St32T a tier i e) l) as [[signal l']|err] eqn:Step.
  - pose proof Step as SourceStep; cbn [AguaL.step] in Step; rewrite T in Step; cbn [AguaL.bind] in Step.
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [|discriminate].
    destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Step; [|discriminate].
    destruct (U j/2 <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value)))) eqn:InBounds; [|discriminate].
    apply Z.ltb_lt in InBounds; assert (PackedBound:U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value)))) by
      (pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia); inversion Step; subst signal l'; split; [reflexivity|].
    destruct (WriteSafe value T j PackedBound) as [Own [Rest LocalSafe]].
    pose proof (@compile_st32t_correct c w l d path a tier i e value j v budget T I E PackedBound Pre Own) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (packed_result_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c)) (union (pairRegion c d i e) (packedRegion w a value j)) d u).
    { apply full_from_memory; [apply scratch_in_pool|exact Frame]. }
    assert (TableFree:~In R15 (pool c)) by (intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl)).
    assert (TempSafe:TableSafe c t w l d (pairRegion c d i e)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold pairRegion,footprint; apply temp_mono; lia. }
    split; [|exact (@pool_steady c d u _ PoolFrame)].
    eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact PoolFrame|exact TableFree|exact SourceStep].
    eapply stack_after_heap_frame; [exact Stack| |apply sizes_set32|reflexivity|exact PoolFrame| |exact Keep].
    + eapply table_word_update; [exact (evaluation_table Eval)|apply word_rest_union; [exact TempSafe|exact Rest]|
        exact PoolFrame|exact TableFree|apply set32_heap_update|exact (packed_result_array Result)].
    + apply local_safe_union; [|exact LocalSafe]. unfold pairRegion,footprint; apply locals_temp_safe.
      pose proof (evaluation_fit Eval); change (8*Z.of_nat (localsCount c+0+tempsE (pairExpr i e))<=wordModulus); lia.
  - exact (@compile_st32t_error c w l d path a tier i e value budget p (AguaL.exec p fuel) err T Step Pre).
Qed.
Print Assumptions compiled_packed_store.
End AguaLCompiledPackedState.
