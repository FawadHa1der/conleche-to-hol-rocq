(** Complete St8 source-step correspondence restores CompilerState. WF and
    the shared invariant derive all evaluation inputs; the only extra
    premise is physical separation of writable byte cells from other objects. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLHeapView AguaLEvalStore AguaLStoreSuffix AguaLByteCommand
  AguaLCompilerWF AguaLWFStoreInputs AguaLTableState AguaLTableByteUpdate AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceState
  AguaLTemps AguaLCompileContext AguaLCompileStmt AguaLExprContract AguaLHeapView AguaLEvalStore AguaLStoreSuffix AguaLByteCommand
  AguaLCompilerWF AguaLWFStoreInputs AguaLTableState AguaLTableByteUpdate AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompiledByteState.
Definition ByteWriteSafe c t w l d a j := ByteSeparated c w d a j /\
  ByteRestSafe c t w l d a (region (targetWord ByteStore (byteBase w a) j) 1) /\
  LocalsSafe c d (region (targetWord ByteStore (byteBase w a) j) 1).
Theorem compiled_byte_store c t path p fuel w l d budget a i e : CompilerState c t w l d budget ->
  stmtWF p (localsCount c) t (AguaL.St8 a i e)=true -> (tempsE (pairExpr i e)<=budget)%nat ->
  (forall j,U j<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)) -> ByteWriteSafe c t w l d a j) ->
  match AguaL.step p (AguaL.exec p fuel) (AguaL.St8 a i e) l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path (AguaL.St8 a i e)) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) (AguaL.St8 a i e))) t w l' u budget /\ Steady c d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St8 a i e)) "ca_error"%string (fun u=>u=d)
  end.
Proof.
  intros State WF Bound WriteSafe; pose proof (compiler_stack State) as Stack; pose proof (stack_evaluation Stack) as Eval.
  pose proof (@evaluation_byte_pre c t p w l d budget a i e Eval WF Bound) as Pre.
  destruct (AguaL.step p (AguaL.exec p fuel) (AguaL.St8 a i e) l) as [[signal l']|err] eqn:Step.
  - pose proof Step as SourceStep; cbn [AguaL.step] in Step.
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [|discriminate].
    destruct (AguaL.evalE e l) as [v|ee] eqn:E; cbn [AguaL.bind] in Step; [|discriminate].
    unfold AguaL.bound in Step; destruct (U j <? Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))) eqn:InBounds; [|discriminate].
    apply Z.ltb_lt in InBounds; inversion Step; subst signal l'; split; [reflexivity|].
    destruct (WriteSafe j InBounds) as [Own [Rest LocalSafe]].
    pose proof (@compile_st8_correct c w l d path a i e j v budget I E InBounds Pre Own) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (byte_result_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c)) (union (pairRegion c d i e) (region (targetWord ByteStore (byteBase w a) j) 1)) d u)
      by (apply full_from_memory; [apply scratch_in_pool|exact Frame]).
    assert (TempSafe:TableSafe c t w l d (pairRegion c d i e)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; unfold pairRegion,footprint; apply temp_mono; lia. }
    split; [|exact (@pool_steady c d u _ PoolFrame)].
    eapply compiler_post_state with (p:=p) (fuel:=fuel);
      [exact State| |exact PoolFrame| |exact SourceStep].
    + eapply stack_after_heap_frame; [exact Stack| |apply sizes_set8|reflexivity|exact PoolFrame| |exact Keep].
      * eapply table_byte_update; [exact (evaluation_table Eval)|apply byte_rest_union; [exact TempSafe|exact Rest]|exact Frame|exact (byte_result_array Result)].
      * apply local_safe_union; [|exact LocalSafe]. unfold pairRegion,footprint; apply locals_temp_safe.
        pose proof (evaluation_fit Eval); change (8*Z.of_nat (localsCount c+0+tempsE (pairExpr i e))<=wordModulus); lia.
    + intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl).
  - exact (@compile_st8_error c w l d path a i e budget p (AguaL.exec p fuel) err Step Pre).
Qed.
Print Assumptions compiled_byte_store.
End AguaLCompiledByteState.
