(** One actual zeroLocals instruction, both allocated-register and owned
    stack destinations, preserves every other represented source local. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64FullFrame
  AguaL AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLExprContract AguaLLoadResultStep AguaLWordStorePrimitive
  AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLAllocationFacts AguaLLocalState AguaLFunctionEntry.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64FullFrame AguaLOperands AguaLCompileExpr AguaLCompileContext AguaLExprContract
  AguaLLoadResultStep AguaLWordStorePrimitive AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLAllocationFacts AguaLLocalState AguaLFunctionEntry.
Set Implicit Arguments.
Module AguaLZeroEntryStep.
Theorem zeroLocal_correct c x d : localOwned c x d ->
  Triple [zeroLocal c x] (fun t=>t=d) (fun t=>LocalStoreResult c x d (W 0) t).
Proof.
  intro Owned; unfold zeroLocal,localOwned in *; destruct (lookupAlloc x (allocation c)) as [r|] eqn:E.
  - eapply triple_weaken; [intros t Eq; exact Eq| |apply move_operand_reg; reflexivity].
    intros t V; apply local_register_result with (r:=r); assumption.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store; [reflexivity|reflexivity|exact Owned]].
    intros t V; apply local_memory_result; assumption.
Qed.
Theorem zeroLocal_locals c l d x : AllocationGood c -> LocalsAt c l d ->
  (x<localsCount c)%nat -> (8*Z.of_nat (localsCount c)<=wordModulus)%Z ->
  Triple [zeroLocal c x] (fun t=>t=d)
    (fun t=>LocalStoreResult c x d (W 0) t /\ LocalsAt c (AguaL.setLoc l x (W 0)) t).
Proof.
  intros Good Locals Bound Fit; eapply triple_weaken; [intros t Eq; exact Eq| |apply zeroLocal_correct].
  - intros t V; split; [exact V|]. eapply locals_after_assignment with (e:=AguaL.Const (W 0));
      [exact Good|exact Locals|exact Bound| |apply local_store_update; exact V].
    cbn [AguaLTemps.AguaLTemps.tempsE]; rewrite Nat.add_0_r; exact Fit.
  - unfold localOwned; destruct (lookupAlloc x (allocation c)) as [r|] eqn:E; [exact I|].
    specialize (Locals x Bound); unfold localValue,localRM in Locals; rewrite E in Locals.
    cbn [operandValue] in Locals; destruct (load 8 (dmem d) (addr d (localSlot x))) eqn:L; [eauto|discriminate].
Qed.
Print Assumptions zeroLocal_locals.
End AguaLZeroEntryStep.
