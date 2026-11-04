(** Actual program lookup, metadata and code-segment closure for the
    source-fuel function induction step. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CallHoare
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLCompiledFunctions
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalFunctionTailComplete AguaLFunctionSimulation.
Import ListNotations X64Words X64 X64Parse X64Layout X64CallHoare
  AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLCompiledFunctions
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalFunctionTailComplete AguaLFunctionSimulation.
Set Implicit Arguments.
Module AguaLPhysicalProgramFunctionTail.
Theorem physical_program_function_tail prog (h:Host prog) G c path entryName xs f args es code p fuel l d F budget :
  let stacks:=stackTable entryName p in
  FunctionSimAt h G p entryName fuel -> LayoutOk G -> programWF (layoutTable G) p=true -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))=true ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c=resultOf (resultsTable p) (nres (layoutTable G)) ->
  (tempsS (allocation c) (resultCount c) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))<=budget)%nat ->
  CallAllowance G c d -> (statementNeed stacks (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))<=stackNeed c)%nat ->
  tailCode c (AguaL.Call xs f args) (AguaL.Return es)=Some code -> (U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall k start K,
  Segment prog k (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))) ->
  Segment prog start (compileFunctions (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks p) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l) h
    (k+List.length (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros stacks Sim L Program Before Alloc Tier WF Domain Minimum Results Budget Allowance Need Selected Fuel k start K Code Functions Conts.
  pose proof (proj1 (andb_true_iff _ _) WF) as [CallWF ReturnWF].
  destruct (proj2 (proj2 (proj2 (@call_wf_parts p (localsCount c) (layoutTable G) xs f args CallWF)))) as [fd [Lookup _]].
  destruct (@compiled_function_lookup p (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks prog start f fd Lookup Functions)
    as [entry Body].
  eapply (@physical_function_tail_complete prog h G c path entryName xs f args es code fd p fuel l d F budget).
  - exact Sim.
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
  - exact Allowance.
  - change (stackOf stacks f<=stackNeed c)%nat; cbn [statementNeed] in Need; lia.
  - exact Selected.
  - exact Fuel.
  - exact Code.
  - exact Body.
  - exact Conts.
Qed.
Print Assumptions physical_program_function_tail.
End AguaLPhysicalProgramFunctionTail.
