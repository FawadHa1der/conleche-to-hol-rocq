(** Complete initialization/body/default-results/RET for calling functions
    whose callees are leaves, including exact optimized tail transfers and
    canonical zero-default source entry via definite-assignment proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare
  AguaL AguaLActualTemps AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLCompilerWF AguaLWFReads
  AguaLTable AguaLDeclaredHeap AguaLParameterEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLDefAssignEntry
  AguaLInitialFlow AguaLTemporaryFit AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost
  AguaLPhysicalReturnAddress AguaLPhysicalEpilogue AguaLPhysicalFunctionFrame AguaLPhysicalFunctionInitialization
  AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLLeafFunctionTail AguaLLeafCallStatements AguaLCallAllowance AguaLFunctionTrees AguaLProgramFunctionFacts AguaLFunctionOutcome AguaLWFFunctionResults.
Import X64Words X64 X64Layout X64Hoare
  AguaLActualTemps AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLCompilerWF AguaLWFReads
  AguaLTable AguaLDeclaredHeap AguaLParameterEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLDefAssignEntry
  AguaLInitialFlow AguaLTemporaryFit AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost
  AguaLPhysicalReturnAddress AguaLPhysicalEpilogue AguaLPhysicalFunctionFrame AguaLPhysicalFunctionInitialization
  AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLLeafFunctionTail AguaLLeafCallStatements AguaLCallAllowance AguaLFunctionTrees AguaLProgramFunctionFacts AguaLFunctionOutcome AguaLWFFunctionResults.
Set Implicit Arguments.
Module AguaLLeafInitializedFunction.
Theorem leaf_initialized_function prog (h:Host prog) G p stacks start f fd fuel l d vs target :
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  stmtCalls (AguaL.body fd)=true -> LeafCallStatement p (AguaL.body fd) ->
  programWF (layoutTable G) p=true -> AguaL.lookup p f=Some fd ->
  LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  MinimumTable (layoutTable G) l -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d (physicalFunctionFrame fd) -> ParameterEntryPre c fd l d vs ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (address (frameTop d (physicalFunctionFrame fd)))=Some (U target) ->
  CallAllowance G c d ->
  Segment prog start (compileFunctions (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks p) ->
  forall k K,
  Segment prog k (AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd) ->
  FunctionExitConts G c (physicalFunctionFrame fd) d
    (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros c Calls Fragment Program Lookup L Memory Domain Minimum R Bounds Pre Counter Return Allowance Functions k K Code Conts.
  pose proof (@program_function_wf p (layoutTable G) f fd Program Lookup) as WF.
  set (budget:=tempsS (allocation c) (resultCount c) (AguaL.body fd)).
  assert (Init:=@physical_function_initialization G c fd l d vs (physicalFunctionFrame fd) budget L Memory eq_refl R Bounds
    (@function_wf_locals_fit p (layoutTable G) fd c WF eq_refl)
    (@physical_function_temporaries c fd eq_refl eq_refl eq_refl)
    (@physical_function_slots c fd eq_refl eq_refl) Pre eq_refl
    (@minimum_table_context c (layoutTable G) l eq_refl Minimum)).
  rewrite function_body_split,<-app_assoc in Code.
  eapply (Init prog h k d K); [eapply segment_app_left; exact Code|reflexivity|].
  intros u [Frame [Post Initialized]].
  pose proof (proj1 Initialized) as Heap.
  eapply (@leaf_function_tail prog h G p stacks start f fd fuel (entrySource fd l vs) u target L Program Lookup Calls Fragment).
  - rewrite Heap; exact Domain.
  - unfold MinimumTable in *; cbn in Heap; intros a n Member; rewrite Heap; apply Minimum,Member.
  - exact Frame.
  - eapply allowance_post; [reflexivity|exact Post|exact Allowance].
  - pose proof (sp_fuel Post); lia.
  - rewrite (spost_top Post),(@protected_return_word G d u (physicalFunctionFrame fd) L Bounds Post); exact Return.
  - exact Functions.
  - eapply segment_app_right; exact Code.
  - eapply function_exit_after_initialization; [exact Post| |exact Conts].
    eapply initialized_heap_outcome with (np:=AguaL.nparams fd) (nl:=AguaL.nlocals fd).
    + rewrite (pe_count Pre); lia.
    + exact (@functionWF_reads p (layoutTable G) fd WF).
    + exact Initialized.
Qed.
Print Assumptions leaf_initialized_function.
End AguaLLeafInitializedFunction.
