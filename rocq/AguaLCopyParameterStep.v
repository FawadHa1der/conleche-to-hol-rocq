(** One actual RSI-to-stack parameter copy: a memory load into RAX followed
    by an owned eight-byte store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate
  AguaLAssignmentCommand AguaLLocalState AguaLWordStorePrimitive AguaLLoadResultStep AguaLCopyResultsContract AguaLFunctionEntry.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate
  AguaLAssignmentCommand AguaLLocalState AguaLWordStorePrimitive AguaLLoadResultStep AguaLCopyResultsContract AguaLFunctionEntry.
Set Implicit Arguments.
Module AguaLCopyParameterStep.
Definition paramAddr d i := addr d (slot RSI (8*Z.of_nat i)).
Definition copyParam i := [movRM RAX (slot RSI (8*Z.of_nat i));movMR (localSlot i) RAX].
Lemma paramAddr_frame d t A B i : FullFrame A B d t -> ~A RSI -> paramAddr t i=paramAddr d i.
Proof. intros F Free; unfold paramAddr,slot,addr; cbn [base index displacement]; rewrite (full_regs F RSI Free); reflexivity. Qed.
Theorem copyParam_correct i d v : load 8 (dmem d) (paramAddr d i)=Some (U v) ->
  (exists old,load 8 (dmem d) (addr d (localSlot i))=Some old) ->
  Triple (copyParam i) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RAX) d (addr d (localSlot i)) v t).
Proof.
  intros Value Owned; unfold copyParam; change (Triple ([movRM RAX (slot RSI (8*Z.of_nat i))]++[movMR (localSlot i) RAX])
    (fun t=>t=d) (fun t=>WordStoreResult (oneReg RAX) d (addr d (localSlot i)) v t)).
  eapply triple_bind; [eapply move_operand_reg with (v:=v); change (option_map W (load 8 (dmem d) (paramAddr d i))=Some v);
    rewrite Value; cbn [option_map]; rewrite W_U; reflexivity|].
  intros ds V; eapply triple_weaken; [intros t E; exact E| |eapply direct_word_store with (value:=v) (target:=addr d (localSlot i));
    [|cbn [operandValue]; rewrite (rv_value V); reflexivity|rewrite (rf_memory (rv_frame V)); exact Owned]].
  - intros t Store; eapply word_store_weaken with (A:=regUnion (oneReg RAX) (fun _=>False));
      [intros r [R|No]; [exact R|contradiction]|eapply word_store_after_frame; [exact (rv_frame V)|exact Store]].
  - eapply addr_regFrame; [exact (rv_frame V)|split; [unfold oneReg; discriminate|exact I]].
Qed.
Lemma copyParam_assignment c i d t v : allocation c=[] ->
  WordStoreResult (oneReg RAX) d (addr d (localSlot i)) v t -> AssignmentResult c i (AguaL.Const (W 0)) d v t.
Proof.
  intros Empty Store; assert (Alloc: lookupAlloc i (allocation c)=None) by (rewrite Empty; reflexivity).
  constructor.
  - eapply full_weaken; [| |exact (word_store_frame Store)].
    + intros r Eq; left; right; left; unfold oneReg in Eq; subst r; unfold scratch; auto.
    + intros q Q; right; unfold localRegion; rewrite Alloc; exact Q.
  - unfold localValue,localRM; rewrite Alloc.
    assert (Addr: addr t (localSlot i)=addr d (localSlot i)).
    { apply (@localSlot_frame d t (oneReg RAX) _ i (word_store_frame Store)); unfold oneReg; discriminate. }
    change (option_map W (load 8 (dmem t) (addr t (localSlot i)))=Some v).
    rewrite Addr,(word_store_memory Store),load_store_word; cbn [option_map]; rewrite W_U; reflexivity.
Qed.
Lemma copyParam_locals c l i d t v : allocation c=[] -> LocalsAt c l d ->
  (i<localsCount c)%nat -> (8*Z.of_nat (localsCount c)<=wordModulus)%Z ->
  WordStoreResult (oneReg RAX) d (addr d (localSlot i)) v t -> LocalsAt c (AguaL.setLoc l i v) t.
Proof.
  intros Empty Locals Bound Fit Store; eapply locals_after_assignment with (e:=AguaL.Const (W 0));
    [apply empty_allocation_good,Empty|exact Locals|exact Bound| |apply copyParam_assignment; assumption].
  cbn [AguaLTemps.AguaLTemps.tempsE]; rewrite Nat.add_0_r; exact Fit.
Qed.
Print Assumptions copyParam_correct.
End AguaLCopyParameterStep.
