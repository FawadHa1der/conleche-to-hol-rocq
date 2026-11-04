(** The external entry checks its own frame. Incoming argument separation
    is needed only after that check succeeds; an insufficient stack exits
    before parameter initialization, including a table below the stack. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaL AguaLCompilerLeaf AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionAllocation AguaLFunctionTrees
  AguaLFunctionPrologue AguaLStackCheckOwnership AguaLHeapView AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalPrologueGeometry
  AguaLNoCallStackFacts AguaLPrologueErrorFrames AguaLFunctionReturnContract AguaLCallingFunction AguaLCallingExecSimulation AguaLProgramFunctionFacts AguaLStackTableBounds AguaLPrologueCallAllowance AguaLCompileProgram AguaLProgramFunctions AguaLFunctionSimulation AguaLEntryStack.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionAllocation AguaLFunctionTrees
  AguaLFunctionPrologue AguaLStackCheckOwnership AguaLHeapView AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLWFCalleeEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalPrologueGeometry
  AguaLNoCallStackFacts AguaLPrologueErrorFrames AguaLFunctionReturnContract AguaLCallingFunction AguaLCallingExecSimulation AguaLProgramFunctionFacts AguaLStackTableBounds AguaLPrologueCallAllowance AguaLCompileProgram AguaLProgramFunctions AguaLFunctionSimulation AguaLEntryStack.
Set Implicit Arguments.
Module AguaLEntryFunction.
Theorem entry_function_complete prog (h:Host prog) G p entry start fd fuel m d vs target :
  let stacks:=stackTable entry p in
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks entry fd in
  programWF (layoutTable G) p=true -> AguaL.lookup p entry=Some fd ->
  Segment prog start (compileProgram (layoutTable G) p entry) ->
  LayoutOk G -> MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m ->
  MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d 0 -> List.length vs=AguaL.nparams fd ->
  ((requiredStack c stacks entry fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z -> IncomingABI fd vs d) ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP)=Some (U target) ->
  forall k K,
  Segment prog k (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks entry fd) ->
  FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks c Program Lookup Whole L Memory Domain Minimum R Bounds Count ABI Counter Return k K Code Conts.
  destruct (Z_le_gt_dec (requiredStack c stacks entry fd) (U (regs d RSP)-Z.of_nat (stackLow G))) as [Room|Lacking].
  - pose proof (@program_functions prog h G p entry start fuel L Program Whole) as Sim.
    eapply Sim; [exact Lookup|exact Memory|exact Domain|exact Minimum|exact R|exact Bounds|exact Count|apply ABI,Room|
      apply entry_unchecked_space|exact Counter|exact Return|exact Code|exact Conts].
  - assert (Space:(0<=U (regs d RSP)-Z.of_nat (stackLow G))%Z).
    { unfold FrameBounds in Bounds; pose proof (U_range (regs d RSP)); lia. }
    assert (Framed:frameless fd=false).
    { destruct (frameless fd) eqn:E; [unfold requiredStack in Lacking; rewrite E in Lacking; lia|reflexivity]. }
    assert (Checked:frameUnchecked c stacks entry (functionFrame fd)=false).
    { apply entry_frame_checked. }
    unfold requiredStack in Lacking; rewrite Framed,Checked in Lacking.
    assert (Limit:load 8 (dmem d) (addr d (slot R15 8))=Some (U (address (stackLow G)))).
    { change (load 8 (dmem d) (descriptor d 8)=Some (U (address (stackLow G)))); rewrite (@descriptor_table_cell G d 8 R); exact (mem_limit Memory). }
    assert (Threshold:(0<=stackThreshold c (functionFrame fd)<wordModulus)%Z).
    { eapply program_threshold_fits; [exact Program|exact Lookup]. }
    assert (Fail:(U (sub (regs d RSP) (address (stackLow G)))<U (W (stackThreshold c (functionFrame fd))))%Z).
    { rewrite stack_distance_unsigned by (rewrite (stack_low_value L); lia).
      rewrite (stack_low_value L),U_W,Z.mod_small by exact Threshold; lia. }
    unfold compileFunction in Code; change (Segment prog k ([Label (functionLabel entry)]++functionPrologue c stacks entry fd++
      AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd)) in Code.
    eapply (@label_triple (functionLabel entry) (fun u=>u=d) prog h k d K); [eapply segment_app_left; exact Code|reflexivity|].
    intros u Eq; subst u; eapply (@prologue_error_post G (frameTop d 0) c stacks entry fd d (address (stackLow G)) Framed Checked Limit Fail).
    + eapply segment_app_left,segment_app_right; exact Code.
    + reflexivity.
    + intros u Post; eapply function_return_exhausted; [exact Conts|exact Post].
Qed.
Print Assumptions entry_function_complete.
End AguaLEntryFunction.
