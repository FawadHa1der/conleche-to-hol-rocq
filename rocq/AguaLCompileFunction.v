(** Actual fnCtx/compileFn computations, including all three prologue forms
    and real RET. [defaultResults] is the Tab.nres projection, kept explicit
    until the complete table constructor is connected. The initial analysis
    map is [some empty], the upstream Ctx.fa default, not unreachable None. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLCompileCond AguaLCompileContext
  AguaLAllocationUses AguaLActualTemps AguaLAllocationFacts AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTrees AguaLFunctionEntry.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr AguaLCompileCond AguaLCompileContext AguaLAllocationUses AguaLActualTemps
  AguaLAllocationFacts AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTrees AguaLFunctionEntry.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompileFunction.
Definition functionContext table defaultResults results stacks f fd := Context table f (AguaL.nlocals fd) (localLabel f 0 "Z")
  (statementResults (AguaL.body fd)) (resultOf results defaultResults) (negb (stmtCalls (AguaL.body fd)))
  (functionAllocation fd) (if stmtCalls (AguaL.body fd) then Some (functionFrame fd) else None)
  (tierOf fd) (statementNeed stacks (AguaL.body fd)) (Some AguaLBce.AguaLBce.empty).
Definition allocateFrame F := [Instruction (Bin Sub (Reg RSP) (Imm (8*Z.of_nat F)))].
Definition releaseFrame F := [Instruction (Bin Add (Reg RSP) (Imm (8*Z.of_nat F)))].
Definition stackThreshold c F := (8*Z.of_nat F+8+8*Z.of_nat (stackNeed c))%Z.
Definition stackCheck c F := [movRR RAX RSP;
  Instruction (Bin Sub (Reg RAX) (RM (Mem (slot R15 8))));
  Instruction (Cmp (Reg RAX) (Imm (stackThreshold c F)));
  Instruction (JumpIf CB "ca_exhausted")].
Definition frameUnchecked c stacks f F := leaf c && optionNatEq (treeFind (nameCode f) stacks) (Some F).
Definition functionPrologue c stacks f fd := if frameless fd then [] else
  if frameUnchecked c stacks f (functionFrame fd) then allocateFrame (functionFrame fd)
  else stackCheck c (functionFrame fd)++allocateFrame (functionFrame fd).
Definition functionEpilogue fd := if frameless fd then [Instruction Ret]
  else releaseFrame (functionFrame fd)++[Instruction Ret].
Definition compileFunction table defaultResults results stacks f fd :=
  let c:=functionContext table defaultResults results stacks f fd in
  [Label (functionLabel f)]++functionPrologue c stacks f fd++functionBody c fd++functionEpilogue fd.
Definition compileFunctions table defaultResults results stacks p :=
  flat_map (fun ffd=>compileFunction table defaultResults results stacks (fst ffd) (snd ffd)) p.
Lemma function_context_allocation_good table defaultResults results stacks f fd :
  AllocationGood (functionContext table defaultResults results stacks f fd).
Proof. apply function_allocation_good with (fd:=fd); reflexivity. Qed.
Lemma function_context_frame table defaultResults results stacks f fd :
  let c:=functionContext table defaultResults results stacks f fd in
  (localsCount c+tempsS (allocation c) (resultCount c) (AguaL.body fd))%nat=functionFrame fd.
Proof. reflexivity. Qed.
Lemma compile_function_frameless table defaultResults results stacks f fd : frameless fd=true ->
  compileFunction table defaultResults results stacks f fd=
  [Label (functionLabel f)]++functionBody (functionContext table defaultResults results stacks f fd) fd++[Instruction Ret].
Proof. intro F; unfold compileFunction,functionPrologue,functionEpilogue; rewrite F; reflexivity. Qed.
Print Assumptions function_context_allocation_good.
End AguaLCompileFunction.
