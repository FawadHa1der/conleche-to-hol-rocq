(** Operand protection from finite allocation and physical separation.
    Local-stack protection is derived from checked frame bounds. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts AguaLAllocationFacts
  AguaLLocalTarget AguaLLocalState AguaLTable AguaLCompilerWF AguaLTableState.
Import ListNotations X64Words X64 X64Frames AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts AguaLAllocationFacts
  AguaLLocalTarget AguaLLocalState AguaLTable AguaLCompilerWF AguaLTableState.
Set Implicit Arguments.
Module AguaLWFLeafSafe.
Definition LocalsSafe c d A := forall x,(x<localsCount c)%nat -> lookupAlloc x (allocation c)=None ->
  wordSafe A (addr d (localSlot x)).
Theorem locals_temp_safe c d first count :
  (8*Z.of_nat (localsCount c+first+count)<=wordModulus)%Z ->
  LocalsSafe c d (tempRegion (regs d RSP) (localsCount c) first count).
Proof. intros Fit x Bound Unallocated j J; rewrite local_slot_offset; eapply local_temp_disjoint; eauto. Qed.
Lemma stable_table_slot off : AddressStable (slot R15 off).
Proof. change (~scratch R15 /\ True); unfold scratch; intuition discriminate. Qed.
Lemma stable_local_slot off : AddressStable (slot RSP off).
Proof. change (~scratch RSP /\ True); unfold scratch; intuition discriminate. Qed.
Theorem simpleWF_safe c t w l d e A : tab c=projectTable t -> AllocationGood c ->
  TableSafe c t w l d A -> LocalsSafe c d A -> exprWF (localsCount c) t e=true ->
  isSimple e=true -> LeafSafe (exprContext c) d e A.
Proof.
  intros Table Good TableSafe LocalSafe WF Simple o Op; destruct e; cbn [isSimple] in Simple; try discriminate;
    cbn [exprWF] in WF; cbn [leafOperand simpleOp] in Op.
  - inversion Op; exact I.
  - change (Some (RM (localRM c n))=Some o) in Op; injection Op as Eq; subst o.
    unfold localRM; destruct (lookupAlloc n (allocation c)) as [r|] eqn:Alloc.
    + exact (proj1 (@allocation_reserved c Good n r Alloc)).
    + split; [apply stable_local_slot|apply LocalSafe; [apply Nat.ltb_lt,WF|exact Alloc]].
  - inversion Op; subst o; split; [apply stable_table_slot|exact (proj1 (safe_table_bytes TableSafe n WF))].
  - inversion Op; subst o; split; [apply stable_table_slot|exact (proj1 (safe_table_words TableSafe (AguaL.tier0 n) WF))].
  - inversion Op; subst o; split; [apply stable_table_slot|].
    change (wordSafe A (descriptor d (tGlobal (tab c) n))); rewrite Table.
    apply (safe_table_globals TableSafe); apply Nat.ltb_lt,WF.
Qed.
Print Assumptions locals_temp_safe.
Print Assumptions simpleWF_safe.
End AguaLWFLeafSafe.
