(** Full actual initialization/body/default-results/RET for call-free
    functions, related to canonical source entry with zero-default locals.
    The remaining entry boundary is the concrete prologue/caller ABI. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare
  AguaL AguaLActualTemps AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLCompilerWF AguaLWFReads
  AguaLTable AguaLDeclaredHeap AguaLParameterEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLDefAssignEntry
  AguaLInitialFlow AguaLTemporaryFit AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost
  AguaLPhysicalReturnAddress AguaLPhysicalEpilogue AguaLPhysicalFunctionFrame AguaLPhysicalFunctionInitialization
  AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionReturn AguaLFunctionOutcome AguaLWFFunctionResults.
Import X64Words X64 X64Layout X64Hoare
  AguaLActualTemps AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLCompilerWF AguaLWFReads
  AguaLTable AguaLDeclaredHeap AguaLParameterEntry AguaLFunctionLocals AguaLFullFunctionEntry AguaLDefAssignEntry
  AguaLInitialFlow AguaLTemporaryFit AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLStatementPost
  AguaLPhysicalReturnAddress AguaLPhysicalEpilogue AguaLPhysicalFunctionFrame AguaLPhysicalFunctionInitialization
  AguaLFunctionBodyContract AguaLFunctionReturnContract AguaLNoCallFunctionReturn AguaLFunctionOutcome AguaLWFFunctionResults.
Set Implicit Arguments.
Module AguaLNoCallInitializedFunction.
Theorem no_call_initialized_function G results stacks f fd p fuel l d vs target :
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd in
  stmtCalls (AguaL.body fd)=false -> functionWF p (layoutTable G) fd=true ->
  LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  MinimumTable (layoutTable G) l -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d (physicalFunctionFrame fd) -> ParameterEntryPre c fd l d vs ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (address (frameTop d (physicalFunctionFrame fd)))=Some (U target) ->
  forall prog (h:Host prog) k K,
  Segment prog k (AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd) ->
  FunctionExitConts G c (physicalFunctionFrame fd) d
    (AguaL.exec p fuel (AguaL.body fd) (AguaL.State (AguaL.heap l) (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros c Calls WF L Memory Domain Minimum R Bounds Pre Counter Return prog h k K Code Conts.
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
  eapply (@no_call_function_return G (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd p fuel
    (entrySource fd l vs) u target Calls L).
  - rewrite Heap; exact Domain.
  - exact Frame.
  - exact (proj1 (proj2 (@functionWF_parts p (layoutTable G) fd WF))).
  - eapply function_results_wf; exact WF.
  - pose proof (sp_fuel Post); lia.
  - rewrite (spost_top Post),(@protected_return_word G d u (physicalFunctionFrame fd) L Bounds Post); exact Return.
  - eapply segment_app_right; exact Code.
  - eapply function_exit_after_initialization; [exact Post| |exact Conts].
    eapply initialized_heap_outcome with (np:=AguaL.nparams fd) (nl:=AguaL.nlocals fd).
    + rewrite (pe_count Pre); lia.
    + exact (@functionWF_reads p (layoutTable G) fd WF).
    + exact Initialized.
Qed.
Print Assumptions no_call_initialized_function.
End AguaLNoCallInitializedFunction.
