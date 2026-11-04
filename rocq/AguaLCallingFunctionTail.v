(** Complete initialized function suffix from the statement member of
    the mutual source-fuel induction, for arbitrary calling bodies. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLAllocationUses AguaLActualTemps AguaLCompileContext AguaLCompileFunction
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompilerWF AguaLProgramFunctionFacts AguaLWFFunctionResults AguaLTable AguaLInitialFlow
  AguaLDeclaredHeap AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalEpilogue
  AguaLCallAllowance AguaLPrologueCallAllowance AguaLCallerEnvironment AguaLLeafCallStatements AguaLCallingExecSimulation
  AguaLFunctionTailAt AguaLFunctionTailBodyAt.
Import ListNotations X64Words X64 X64Layout AguaLAllocationUses AguaLActualTemps AguaLCompileContext AguaLCompileFunction
  AguaLFunctionAllocation AguaLFunctionTrees AguaLCompilerWF AguaLProgramFunctionFacts AguaLWFFunctionResults AguaLTable AguaLInitialFlow
  AguaLDeclaredHeap AguaLFramedState AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalEpilogue
  AguaLCallAllowance AguaLPrologueCallAllowance AguaLCallerEnvironment AguaLLeafCallStatements AguaLCallingExecSimulation
  AguaLFunctionTailAt AguaLFunctionTailBodyAt.
Set Implicit Arguments.
Module AguaLCallingFunctionTail.
Theorem calling_function_tail prog (h:Host prog) G p entryName f fd fuel l d target :
  let stacks:=stackTable entryName p in
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) (resultsTable p) stacks f fd in
  CallingExecSimAt h G p entryName fuel -> LayoutOk G -> programWF (layoutTable G) p=true -> AguaL.lookup p f=Some fd ->
  stmtCalls (AguaL.body fd)=true ->
  DeclaredHeap (layoutTable G) (AguaL.heap l) -> MinimumTable (layoutTable G) l ->
  FramedState G c l d (physicalFunctionFrame fd) (tempsS (allocation c) (resultCount c) (AguaL.body fd)) -> CallAllowance G c d ->
  (U (regs d R14)<Z.of_nat fuel)%Z ->
  load 8 (dmem d) (address (frameTop d (physicalFunctionFrame fd)))=Some (U target) ->
  FunctionTailRefinesAt h G c p fuel l d fd target.
Proof.
  intros stacks c Exec L Program Lookup Calling Domain Minimum Before Allowance Counter Return.
  pose proof (@program_function_wf p (layoutTable G) f fd Program Lookup) as WF.
  eapply function_tail_body_at; [exact L|reflexivity| |eapply function_results_wf; exact WF|exact (framed_bounds Before)|exact Return|].
  - intros Fw Tail; unfold c in Tail; cbn [functionContext tailFrame] in Tail; rewrite Calling in Tail; inversion Tail; subst Fw.
    unfold physicalFunctionFrame; rewrite (@calling_function_framed fd Calling); reflexivity.
  - eapply Exec.
    + exact Domain.
    + constructor; [apply calling_allocation_empty,Calling|apply calling_tier_none,Calling|reflexivity|exact Minimum|exact Allowance].
    + exact Before.
    + exact (proj1 (proj2 (@functionWF_parts p (layoutTable G) fd WF))).
    + lia.
    + split; [apply Nat.le_refl|eapply function_results_wf; exact WF].
    + reflexivity.
    + exact Counter.
Qed.
Print Assumptions calling_function_tail.
End AguaLCallingFunctionTail.
