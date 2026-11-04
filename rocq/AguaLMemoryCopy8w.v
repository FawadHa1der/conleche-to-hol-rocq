(** Exact Copy8W from actual WF, shared MemoryState and address layout.
    Both bounds-error paths are proved without any endpoint premise on
    invalid ranges; successful copies restore the entire shared state. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaL AguaLBce AguaLBceFacts AguaLBceState
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLHeapView AguaLWordArrays AguaLCopyWordPointers
  AguaLCopy64Errors AguaLCopy8wCommand AguaLCopy8wErrors AguaLCopy8wRefinement AguaLRomRead AguaLTable AguaLTableState AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFBulkInputs AguaLWFWordSetup AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDeclaredHeap AguaLHeapUpdateDomains
  AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters AguaLMemoryState AguaLNormalStatement
  AguaLCopySharedGeometry AguaLCopyRegions AguaLTableCopyUpdate AguaLAddressLayout AguaLCopyByteGeometry AguaLMemoryCopy64.
Import ListNotations X64Words X64 X64Hoare X64Frames X64FullFrame X64Ownership X64ExitHoare AguaLBce AguaLBceFacts AguaLBceState
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLCompileStmt AguaLCompilerWF AguaLHeapView AguaLWordArrays AguaLCopyWordPointers
  AguaLCopy64Errors AguaLCopy8wCommand AguaLCopy8wErrors AguaLCopy8wRefinement AguaLRomRead AguaLTable AguaLTableState AguaLEvaluationState AguaLStackState AguaLCompilerState
  AguaLWFBulkInputs AguaLWFWordSetup AguaLWFLeafSafe AguaLHeapStackFrame AguaLHeapWriteRegions AguaLDeclaredHeap AguaLHeapUpdateDomains
  AguaLDirectReturnFacts AguaLCommandRegisters AguaLStableBases AguaLSteadyRegisters AguaLMemoryState AguaLNormalStatement
  AguaLCopySharedGeometry AguaLCopyRegions AguaLTableCopyUpdate AguaLAddressLayout AguaLCopyByteGeometry AguaLMemoryCopy64.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLMemoryCopy8w.
Theorem memory_copy8w c t path p fuel w l d budget da di sa si n : MemoryState c t w l d budget -> AddressLayout t w l d ->
  stmtWF p (localsCount c) t (AguaL.Copy8W da di sa si n)=true -> (1<=budget)%nat ->
  NormalRefines c t path p fuel w l d budget (AguaL.Copy8W da di sa si n).
Proof.
  intros State Layout WF Budget; pose proof (memory_compiler State) as Compiler; pose proof (compiler_stack Compiler) as Stack;
    pose proof (stack_evaluation Stack) as Eval; pose proof (evaluation_table Eval) as Table.
  assert (TempAddress:addr d (tmp (exprContext c) 0)=tmpAddr (regs d RSP) (localsCount c) 0) by apply tmpAddr_slot.
  cbn [stmtWF] in WF; rewrite !andb_true_iff in WF; destruct WF as [[[[DA DI] SA] SI] N].
  destruct (@wordWF_inputs c t w l d da di n Table (evaluation_locals Eval) DA DI N) as [ad [ai [count [ED [EI [EN Dest]]]]]].
  destruct (@byteWF_inputs c t w l d sa si n Table (evaluation_locals Eval) SA SI N) as [aj [count' [EJ [EN' Source]]]].
  rewrite EN in EN'; inversion EN'; subst count'.
  pose proof (@warrWF_domain c t w l d da ad Table (evaluation_locals Eval) DA ED) as DAD.
  assert (Values:Copy8wEvaluated l da di si n ad ai aj count) by (constructor; assumption).
  pose proof (@copy8w_step_evaluated p (AguaL.exec p fuel) l da di sa si n ad ai aj count Values) as Step.
    assert (Temp:TableSafe c t w l d (region (addr d (tmp (exprContext c) 0)) 8)).
    { eapply table_safe_mono; [|exact (evaluation_separate Eval)]; intros q Q; exists 0%nat; split; [lia|rewrite TempAddress in Q; exact Q]. }
  unfold NormalRefines; rewrite Step.
  destruct ((U ai+U count<=?Z.of_nat (List.length (AguaL.words (AguaL.heap l) ad))) &&
    (U aj+U count<=?sourceLength l sa)) eqn:Ranges; split; try reflexivity.
  - apply andb_true_iff in Ranges; destruct Ranges as [DB SB]; apply Z.leb_le in DB,SB.
    assert (Owned:exists old,load 8 (dmem d) (addr d (tmp (exprContext c) 0))=Some old).
    { rewrite TempAddress; apply (evaluation_reserved Eval); lia. }
    pose proof (@copy8wCode_correct c path w l da di sa si n d ad ai aj count
      (evaluation_allocation Eval) Source SB (word_inputs_bound Dest DB)
      (@declared_word_arrays c t w l d (memory_domain State) Table) (@declared_arrays_fit c t w l d (memory_domain State) Table)
      (@shared_word_arrays_separated c t w l d Table (memory_domain State) (memory_separate State))
      (@shared_word_arrays_away c t w l d budget Eval (memory_domain State) Budget)
      (@source_safe_contents _ _ _ _ _ _ (@table_source_safe c t w l d sa _ (table_projection Table) Temp SA))
      (@shared_byte_word_separation c t w l d sa Table (memory_domain State) (memory_separate State) SA) Owned
      (@source_copy_endpoint c t w l d sa aj count (table_projection Table) Layout SA SB)) as Correct.
    eapply triple_weaken; [intros u Eq; exact Eq| |exact (@triple_keeps _ _ _ d eq_refl Correct)].
    intros u [Result Keep]; pose proof (copy8w_frame Result) as Frame.
    assert (PoolFrame:FullFrame (fun r=>In r (pool c))
      (union (region (addr d (tmp (exprContext c) 0)) 8) (region (wordPointer (wordBase w ad) ai) (8*Z.to_nat (U count)))) d u).
    { eapply full_weaken; [intros r R; apply scratch_in_pool,copy_step_scratch,R|intros q Q; exact Q|exact Frame]. }
    assert (Bases:StableBases d u) by (eapply pool_stable_bases; exact PoolFrame).
    assert (Free:~In R15 (pool c)) by (intro Member; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Member))) eq_refl)).
    assert (Sizes:SameSizes l (AguaL.setHeap l (AguaL.copy8w (AguaL.heap l) ad ai (AguaL.src8 (AguaL.heap l) sa) aj (Z.to_nat (U count))))) by apply size_copy8w.
    assert (Write:WordWriteRegion c t w l d ad (region (wordPointer (wordBase w ad) ai) (8*Z.to_nat (U count)))).
    { rewrite wordPointer_offset; apply shared_copy_region; [exact Table|exact (memory_separate State)|exact DAD|].
      pose proof (U_range ai); pose proof (U_range count); lia. }
    assert (Run:AguaL.step p (AguaL.exec p fuel) (AguaL.Copy8W da di sa si n) l=
      AguaL.Ok (AguaL.Normal,AguaL.setHeap l (AguaL.copy8w (AguaL.heap l) ad ai (AguaL.src8 (AguaL.heap l) sa) aj (Z.to_nat (U count))))).
    { exact Step. }
    split; [|eapply pool_steady; exact PoolFrame]; eapply memory_post_state; [exact State| |exact Bases|exact Run].
    eapply compiler_post_state with (p:=p) (fuel:=fuel); [exact Compiler| |exact PoolFrame|exact Free|exact Run].
    eapply stack_after_heap_frame; [exact Stack| |exact Sizes|reflexivity|exact PoolFrame| |exact Keep].
    + eapply table_copy_update; [exact Table|exact DAD|exact Temp|exact Write|exact Sizes|apply copy8w_heap_update|
        exact (copy8w_arrays Result)|exact PoolFrame|exact Free].
    + apply local_safe_union; [|exact (write_region_locals Write)].
      intros x X Alloc i I Q; apply (@locals_temp_safe c d 0 budget ltac:(rewrite Nat.add_0_r; exact (evaluation_fit Eval)) x X Alloc i I).
      exists 0%nat; split; [lia|rewrite TempAddress in Q; exact Q].
  - apply andb_false_iff in Ranges; cbn [compileS]; eapply copy8wCode_error;
      [exact (evaluation_allocation Eval)|exact Source|exact Dest|].
    destruct Ranges as [DB|SB]; [right; apply Z.leb_gt,DB|left; apply Z.leb_gt,SB].
Qed.
Print Assumptions memory_copy8w.
End AguaLMemoryCopy8w.
