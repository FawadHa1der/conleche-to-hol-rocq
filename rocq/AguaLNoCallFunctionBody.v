(** Actual function-context specialization of the structural compiler proof.
    No statement/callee simulation is assumed. Entry setup and epilogue
    composition are separate physical obligations. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLTable
  AguaLDeclaredHeap AguaLFramedState AguaLPhysicalLayout AguaLNoCallStatements AguaLNoCallCompiler
  AguaLAllocationUses AguaLFunctionAllocation AguaLCompileFunction AguaLFunctionBodyContract AguaLFunctionBodyRefinement.
Import X64Words X64 AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLTable
  AguaLDeclaredHeap AguaLFramedState AguaLPhysicalLayout AguaLNoCallStatements AguaLNoCallCompiler
  AguaLAllocationUses AguaLFunctionAllocation AguaLCompileFunction AguaLFunctionBodyContract AguaLFunctionBodyRefinement.
Set Implicit Arguments.
Module AguaLNoCallFunctionBody.
Theorem no_call_function_commands G table defaultResults results stacks f fd p fuel l d F :
  let c:=functionContext table defaultResults results stacks f fd in
  let budget:=tempsS (allocation c) (resultCount c) (AguaL.body fd) in
  stmtCalls (AguaL.body fd)=false -> LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  FramedState G c l d F budget -> stmtWF p (AguaL.nlocals fd) (layoutTable G) (AguaL.body fd)=true ->
  (statementResults (AguaL.body fd)<=nres (layoutTable G))%nat ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> FunctionCommandsRefines G c p fuel l d F fd.
Proof.
  intros c budget Calls L Domain State WF Count Counter.
  eapply function_commands_refines with (budget:=budget); [exact L|reflexivity| |exact Count|].
  - unfold c,functionContext; cbn [tailFrame]; rewrite Calls; reflexivity.
  - eapply no_call_exec_refines; [apply no_call_complete,Calls|exact L|exact Domain|exact State|exact WF|lia| |exact Counter].
    unfold c; cbn [functionContext resultCount]; lia.
Qed.
Print Assumptions no_call_function_commands.
End AguaLNoCallFunctionBody.
