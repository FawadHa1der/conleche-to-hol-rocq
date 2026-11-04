(** Complete actual calling-function entry/body/RET with sufficient checked
    stack space, for bodies whose callees are call-free. The real prologue
    establishes every subsequent Call allowance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64RegFrame
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionPrologue AguaLStackCheckOwnership
  AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLMachineLocals AguaLWFCalleeEntry AguaLFullFunctionEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalPrologue AguaLPhysicalEntryPost AguaLPhysicalEpilogue AguaLFunctionReturnContract AguaLLeafInitializedFunction AguaLLeafCallStatements AguaLFunctionTrees AguaLProgramFunctionFacts AguaLPrologueCallAllowance.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64RegFrame
  AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionPrologue AguaLStackCheckOwnership
  AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLMachineLocals AguaLWFCalleeEntry AguaLFullFunctionEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalPrologue AguaLPhysicalEntryPost AguaLPhysicalEpilogue AguaLFunctionReturnContract AguaLLeafInitializedFunction AguaLLeafCallStatements AguaLFunctionTrees AguaLProgramFunctionFacts AguaLPrologueCallAllowance.
Set Implicit Arguments.
Module AguaLLeafFunction.
Theorem leaf_function prog (h:Host prog) G p stacks start f fd fuel m d vs target :
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  stmtCalls (AguaL.body fd)=true -> LeafCallStatement p (AguaL.body fd) ->
  programWF (layoutTable G) p=true -> AguaL.lookup p f=Some fd ->
  LayoutOk G -> MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m ->
  MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d 0 -> List.length vs=AguaL.nparams fd -> IncomingABI fd vs d ->
  (requiredStack c stacks f fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP)=Some (U target) ->
  Segment prog start (compileFunctions (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks p) ->
  forall k K,
  Segment prog k (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd) ->
  FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros c Calls Fragment Program Lookup L Memory Domain Minimum R Bounds Count ABI Room Counter Return Functions k K Code Conts.
  pose proof (@program_function_wf p (layoutTable G) f fd Program Lookup) as WF.
  pose proof (@functionWF_callee_entry (layoutTable G) p (resultsTable p) stacks f fd d vs WF Count ABI) as Entry.
  pose proof (@physical_prologue G c stacks f fd m d vs L Memory R Bounds Entry Room) as Prologue.
  assert (Prefix:Triple ([Label (functionLabel f)]++functionPrologue c stacks f fd) (fun u=>u=d)
    (fun u=>PhysicalPrologueResult G c fd m vs d u)).
  { eapply triple_app; [apply label_triple|exact Prologue]. }
  assert (Codes:Segment prog k (([Label (functionLabel f)]++functionPrologue c stacks f fd)++
    (AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd))).
  { unfold compileFunction in Code; change (Segment prog k ([Label (functionLabel f)]++functionPrologue c stacks f fd++
      AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd)) in Code.
    rewrite <-!app_assoc; exact Code. }
  eapply (Prefix prog h k d K); [eapply segment_app_left; exact Codes|reflexivity|].
  intros u After; pose proof (rv_frame (pp_registers After)) as Frame.
  eapply (@leaf_initialized_function prog h G p stacks start f fd fuel (machineSource m c u) u vs target Calls Fragment Program Lookup L).
  - exact (pp_memory After).
  - exact Domain.
  - exact Minimum.
  - rewrite (rf_regs Frame R15); [exact R|unfold prologueRegisters,regUnion,oneReg; intuition discriminate].
  - exact (pp_bounds After).
  - exact (pp_parameters After).
  - rewrite (rf_regs Frame R14); [exact Counter|unfold prologueRegisters,regUnion,oneReg; intuition discriminate].
  - rewrite (pp_top After),(rf_memory Frame); unfold frameTop; rewrite Nat.mul_0_r,Nat.add_0_r,address_coordinate; exact Return.
  - eapply calling_prologue_allowance; [exact Calls|exact Room|exact (rv_value (pp_registers After))].
  - exact Functions.
  - eapply segment_app_right; exact Codes.
  - eapply function_exit_after_prologue; [exact After|exact Conts].
Qed.
Print Assumptions leaf_function.
End AguaLLeafFunction.
