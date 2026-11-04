(** Actual program metadata and concrete compileFunctions segments close
    the complete optimized tail-call statement for call-free callees. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64CallHoare
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLCompiledFunctions
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalTailComplete.
Import ListNotations X64Words X64 X64Parse X64Layout X64CallHoare
  AguaLAllocationUses AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLCompileFunction AguaLFunctionTrees AguaLCompilerWF AguaLActualTemps
  AguaLTable AguaLInitialFlow AguaLDeclaredHeap AguaLWFCallFacts AguaLProgramFunctionFacts AguaLResultsTableFacts AguaLCompiledFunctions
  AguaLFramedState AguaLPhysicalLayout AguaLStatementContract AguaLCallAllowance AguaLPhysicalTailComplete.
Set Implicit Arguments.
Module AguaLPhysicalProgramTail.
Theorem physical_program_tail G c path stacks xs f args es code p fuel l d F budget :
  LayoutOk G -> programWF (layoutTable G) p=true -> FramedState G c l d F budget -> allocation c=[] -> tierVariable c=None ->
  stmtWF p (localsCount c) (layoutTable G) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))=true ->
  (forall fd,AguaL.lookup p f=Some fd -> stmtCalls (AguaL.body fd)=false) ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  functionResults c=resultOf (resultsTable p) (nres (layoutTable G)) ->
  (tempsS (allocation c) (resultCount c) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))<=budget)%nat ->
  CallAllowance G c d -> (statementNeed stacks (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))<=stackNeed c)%nat ->
  tailCode c (AguaL.Call xs f args) (AguaL.Return es)=Some code -> (U (regs d R14)<=Z.of_nat fuel)%Z ->
  forall prog (h:Host prog) k start K,
  Segment prog k (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es))) ->
  Segment prog start (compileFunctions (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks p) ->
  StatementConts G c F budget d (AguaL.step p (AguaL.exec p fuel) (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)) l) h
    (k+List.length (compileS c path (AguaL.Seq (AguaL.Call xs f args) (AguaL.Return es)))) K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros L Program Before Alloc Tier WF Leaves Domain Minimum Results Budget Allowance Need Selected Fuel prog h k start K Code Functions Conts.
  pose proof (proj1 (andb_true_iff _ _) WF) as [CallWF ReturnWF].
  destruct (proj2 (proj2 (proj2 (@call_wf_parts p (localsCount c) (layoutTable G) xs f args CallWF)))) as [fd [Lookup _]].
  destruct (@compiled_function_lookup p (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks prog start f fd Lookup Functions)
    as [entry Body].
  eapply (@physical_tail_complete G c path (resultsTable p) stacks xs f args es code fd p fuel l d F budget).
  - exact L.
  - exact Before.
  - exact Alloc.
  - exact Tier.
  - exact WF.
  - exact Lookup.
  - apply Leaves,Lookup.
  - eapply program_function_wf; [exact Program|exact Lookup].
  - exact Domain.
  - exact Minimum.
  - rewrite Results; exact (@results_table_lookup p (layoutTable G) f fd (nres (layoutTable G)) Program Lookup).
  - exact Budget.
  - exact Allowance.
  - cbn [statementNeed] in Need; lia.
  - exact Selected.
  - exact Fuel.
  - exact Code.
  - exact Body.
  - exact Conts.
Qed.
Print Assumptions physical_program_tail.
End AguaLPhysicalProgramTail.
