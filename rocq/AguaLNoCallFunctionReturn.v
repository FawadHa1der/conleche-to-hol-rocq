(** All call-free function bodies, from the initialized physical state
    through the actual RET, including every failure endpoint. Initialization
    and the caller ABI are not silently assumed to follow from this theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLTable
  AguaLDeclaredHeap AguaLFramedState AguaLPhysicalLayout AguaLStatementPost AguaLAllocationUses AguaLFunctionAllocation
  AguaLCompileFunction AguaLPhysicalEpilogue AguaLNoCallFunctionBody AguaLFunctionReturnContract AguaLFunctionReturnRefinement.
Import X64Words X64 AguaLActualTemps AguaLCompileContext AguaLCompilerWF AguaLTable
  AguaLDeclaredHeap AguaLFramedState AguaLPhysicalLayout AguaLStatementPost AguaLAllocationUses AguaLFunctionAllocation
  AguaLCompileFunction AguaLPhysicalEpilogue AguaLNoCallFunctionBody AguaLFunctionReturnContract AguaLFunctionReturnRefinement.
Set Implicit Arguments.
Module AguaLNoCallFunctionReturn.
Theorem no_call_function_return G table defaultResults results stacks f fd p fuel l d target :
  let c:=functionContext table defaultResults results stacks f fd in
  let budget:=tempsS (allocation c) (resultCount c) (AguaL.body fd) in
  stmtCalls (AguaL.body fd)=false -> LayoutOk G -> DeclaredHeap (layoutTable G) (AguaL.heap l) ->
  FramedState G c l d (physicalFunctionFrame fd) budget -> stmtWF p (AguaL.nlocals fd) (layoutTable G) (AguaL.body fd)=true ->
  (statementResults (AguaL.body fd)<=nres (layoutTable G))%nat -> (U (regs d R14)<Z.of_nat fuel)%Z ->
  load 8 (dmem d) (address (frameTop d (physicalFunctionFrame fd)))=Some (U target) ->
  FunctionTailRefines G c p fuel l d fd target.
Proof.
  intros c budget Calls L Domain State WF Count Counter Return.
  eapply function_tail_refines; [exact L|exact (framed_bounds State)|exact Return|].
  eapply no_call_function_commands; [exact Calls|exact L|exact Domain|exact State|exact WF|exact Count|exact Counter].
Qed.
Print Assumptions no_call_function_return.
End AguaLNoCallFunctionReturn.
