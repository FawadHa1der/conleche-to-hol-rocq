(** The checked prologue's actual threshold creates the call allowance
    after frame allocation. It is not an extra initial stack assumption. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLAllocationUses AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLFunctionPrologue AguaLStackOwnership AguaLStackCheckOwnership AguaLPhysicalLayout AguaLCallAllowance.
Import X64Words X64 AguaLAllocationUses AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLCompileFunction
  AguaLFunctionPrologue AguaLStackOwnership AguaLStackCheckOwnership AguaLPhysicalLayout AguaLCallAllowance.
Set Implicit Arguments.
Module AguaLPrologueCallAllowance.
Lemma calling_function_framed fd : stmtCalls (AguaL.body fd)=true -> frameless fd=false.
Proof. intro Calls; unfold frameless; rewrite Calls; reflexivity. Qed.
Theorem checked_prologue_allowance G c stacks f fd d u : frameless fd=false -> frameUnchecked c stacks f (functionFrame fd)=false ->
  (requiredStack c stacks f fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z ->
  regs u RSP=frameBase fd (regs d RSP) -> CallAllowance G c u.
Proof.
  intros Framed Checked Room Stack.
  unfold requiredStack in Room; rewrite Framed,Checked in Room; unfold stackThreshold in Room.
  unfold CallAllowance; rewrite Stack; unfold frameBase; rewrite Framed,subtract_small; lia.
Qed.
Theorem calling_prologue_allowance G table default results stacks f fd d u : stmtCalls (AguaL.body fd)=true ->
  let c:=functionContext table default results stacks f fd in
  (requiredStack c stacks f fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z ->
  regs u RSP=frameBase fd (regs d RSP) -> CallAllowance G c u.
Proof.
  intros Calls c Room Stack; eapply checked_prologue_allowance; [apply calling_function_framed,Calls| |exact Room|exact Stack].
  unfold frameUnchecked,c; cbn [functionContext leaf]; rewrite Calls; reflexivity.
Qed.
Print Assumptions calling_prologue_allowance.
End AguaLPrologueCallAllowance.
