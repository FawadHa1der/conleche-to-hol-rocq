(** Actual program lookup, metadata and code-segment closure for the
    source-fuel function induction step. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CallHoare
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLCompiledFunctions
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalFunctionCallComplete AguaLFunctionSimulation.
Import ListNotations X64Words X64 X64Parse X64Layout X64CallHoare
  AguaLAllocationUses AguaLCompileContext AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLCompiledFunctions
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalFunctionCallComplete AguaLFunctionSimulation.
Set Implicit Arguments.
Module AguaLPhysicalProgramFunctionCall.
Theorem physical_program_function_call prog (h:Host prog) G c path entryName xs f args p fuel l d F budget :
  let stacks:=stackTable entryName p in
  FunctionSimAt h G p entryName fuel -> LayoutOk G -> programWF (layoutTable G) p=true -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Call xs f args)=true ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c=resultOf (resultsTable p) (nres (layoutTable G)) ->
  (tempsS (allocation c) (resultCount c) (AguaL.Call xs f args)<=budget)%nat ->
  CallAllowance G c d -> (statementNeed stacks (AguaL.Call xs f args)<=stackNeed c)%nat ->
  (U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall k start K,
  Segment prog k (compileS c path (AguaL.Call xs f args)) ->
  Segment prog start (compileFunctions (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks p) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Call xs f args) l) h
    (k+List.length (compileS c path (AguaL.Call xs f args))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks Sim L Program Before Alloc Tier WF Domain Minimum Results Budget Allowance Need Fuel k start K Code Functions Conts.
  destruct (proj2 (proj2 (proj2 (@call_wf_parts p (localsCount c) (layoutTable G) xs f args WF)))) as [fd [Lookup _]].
  destruct (@compiled_function_lookup p (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks prog start f fd Lookup Functions)
    as [entry Body].
  eapply (@physical_function_call_complete prog h G c path entryName xs f args fd p fuel l d F budget).
  - exact Sim.
  - exact Program.
  - exact L.
  - exact Before.
  - exact Alloc.
  - exact Tier.
  - exact WF.
  - exact Lookup.
  - exact Domain.
  - exact Minimum.
  - rewrite Results; exact (@results_table_lookup p (layoutTable G) f fd (nres (layoutTable G)) Program Lookup).
  - exact Budget.
  - eapply allowance_call_room; exact Allowance.
  - eapply allowance_unchecked; [exact Allowance|exact Need].
  - exact Fuel.
  - exact Code.
  - exact Body.
  - exact Conts.
Qed.
Print Assumptions physical_program_function_call.
End AguaLPhysicalProgramFunctionCall.
