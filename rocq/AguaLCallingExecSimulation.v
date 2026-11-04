(** Companion statement induction predicate with actual caller metadata
    and stack allowance. The predicate ranges over every source statement. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileContext AguaLActualTemps AguaLCompilerWF AguaLFunctionAllocation AguaLFunctionTrees AguaLTable
  AguaLDeclaredHeap AguaLPhysicalLayout AguaLFramedState AguaLCallerEnvironment AguaLStatementAt.
Import X64Words X64 X64Layout AguaLCompileContext AguaLActualTemps AguaLCompilerWF AguaLFunctionAllocation AguaLFunctionTrees AguaLTable
  AguaLDeclaredHeap AguaLPhysicalLayout AguaLFramedState AguaLCallerEnvironment AguaLStatementAt.
Set Implicit Arguments.
Module AguaLCallingExecSimulation.
Definition CallingExecSimAt prog (h:Host prog) G p entryName fuel := forall s c path l d F budget,
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> CallerEnvironment G c p l d -> FramedState G c l d F budget ->
  stmtWF p (localsCount c) (layoutTable G) s=true -> (tempsS (allocation c) (resultCount c) s<=budget)%nat ->
  (statementResults s<=resultCount c<=nres (layoutTable G))%nat -> (statementNeed (stackTable entryName p) s<=stackNeed c)%nat ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> StatementExecRefinesAt h G c path p fuel l d F budget s.
End AguaLCallingExecSimulation.
