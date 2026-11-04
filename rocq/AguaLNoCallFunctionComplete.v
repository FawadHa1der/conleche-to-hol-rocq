(** Complete real compileFunction refinement for call-free functions,
    including the actual insufficient-stack edge. Only unchecked functions
    require the caller's advertised stack allowance; checked functions
    branch to ca_exhausted when their physical space is insufficient. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaL AguaLCompilerLeaf AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionAllocation AguaLFunctionTrees
  AguaLFunctionPrologue AguaLStackCheckOwnership AguaLHeapView AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalPrologueGeometry
  AguaLNoCallStackFacts AguaLPrologueErrorFrames AguaLFunctionReturnContract AguaLNoCallFunction.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionAllocation AguaLFunctionTrees
  AguaLFunctionPrologue AguaLStackCheckOwnership AguaLHeapView AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalPrologueGeometry
  AguaLNoCallStackFacts AguaLPrologueErrorFrames AguaLFunctionReturnContract AguaLNoCallFunction.
Set Implicit Arguments.
Module AguaLNoCallFunctionComplete.
Definition UncheckedSpace G c stacks f fd d := frameless fd=false -> frameUnchecked c stacks f (functionFrame fd)=true ->
  (8*Z.of_nat (functionFrame fd)<=U (regs d RSP)-Z.of_nat (stackLow G))%Z.
Theorem no_call_function_complete G results stacks f fd p fuel m d vs target :
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd in
  stmtCalls (AguaL.body fd)=false -> functionWF p (layoutTable G) fd=true ->
  LayoutOk G -> MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m ->
  MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d 0 -> List.length vs=AguaL.nparams fd -> IncomingABI fd vs d -> UncheckedSpace G c stacks f fd d ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP)=Some (U target) ->
  forall prog (h:Host prog) k K,
  Segment prog k (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd) ->
  FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros c Calls WF L Memory Domain Minimum R Bounds Count ABI Unchecked Counter Return prog h k K Code Conts.
  destruct (Z_le_gt_dec (requiredStack c stacks f fd) (U (regs d RSP)-Z.of_nat (stackLow G))) as [Room|Lacking].
  - eapply no_call_function; [exact Calls|exact WF|exact L|exact Memory|exact Domain|exact Minimum|exact R|exact Bounds|
      exact Count|exact ABI|exact Room|exact Counter|exact Return|exact Code|exact Conts].
  - assert (Space:(0<=U (regs d RSP)-Z.of_nat (stackLow G))%Z).
    { unfold FrameBounds in Bounds; pose proof (U_range (regs d RSP)); lia. }
    assert (Framed:frameless fd=false).
    { destruct (frameless fd) eqn:Frameless; [unfold requiredStack in Lacking; rewrite Frameless in Lacking; lia|reflexivity]. }
    assert (Checked:frameUnchecked c stacks f (functionFrame fd)=false).
    { destruct (frameUnchecked c stacks f (functionFrame fd)) eqn:Selected; [|reflexivity].
      pose proof (Unchecked Framed Selected); unfold requiredStack in Lacking; rewrite Framed,Selected in Lacking; lia. }
    unfold requiredStack in Lacking; rewrite Framed,Checked in Lacking.
    assert (Limit:load 8 (dmem d) (addr d (slot R15 8))=Some (U (address (stackLow G)))).
    { change (load 8 (dmem d) (descriptor d 8)=Some (U (address (stackLow G)))); rewrite (@descriptor_table_cell G d 8 R); exact (mem_limit Memory). }
    assert (Threshold:(0<=stackThreshold c (functionFrame fd)<wordModulus)%Z).
    { eapply no_call_threshold_fits; [exact WF|exact Calls]. }
    assert (Fail:(U (sub (regs d RSP) (address (stackLow G)))<U (W (stackThreshold c (functionFrame fd))))%Z).
    { rewrite stack_distance_unsigned by (rewrite (stack_low_value L); lia).
      rewrite (stack_low_value L),U_W,Z.mod_small by exact Threshold; lia. }
    unfold compileFunction in Code; change (Segment prog k ([Label (functionLabel f)]++functionPrologue c stacks f fd++
      AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd)) in Code.
    eapply (@label_triple (functionLabel f) (fun u=>u=d) prog h k d K); [eapply segment_app_left; exact Code|reflexivity|].
    intros u Eq; subst u; eapply (@prologue_error_post G (frameTop d 0) c stacks f fd d (address (stackLow G)) Framed Checked Limit Fail).
    + eapply segment_app_left,segment_app_right; exact Code.
    + reflexivity.
    + intros u Post; eapply function_return_exhausted; [exact Conts|exact Post].
Qed.
Print Assumptions no_call_function_complete.
End AguaLNoCallFunctionComplete.
