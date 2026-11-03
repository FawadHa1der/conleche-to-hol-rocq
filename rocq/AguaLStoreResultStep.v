(** One exact storeRes iteration copies a register or table result into the
    caller's stack local. The caller has no allocated register locals, as
    required by the compiler's non-leaf calling invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLCompileValues
  AguaLWordStorePrimitive AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLResultsContract AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLCompileValues
  AguaLWordStorePrimitive AguaLLocalTarget AguaLLocalUpdate AguaLAssignmentCommand AguaLResultsContract AguaLLoadResultStep.
Set Implicit Arguments.
Module AguaLStoreResultStep.
Definition storeResultOne table x i := if (i<?maxRes)%nat then [movMR (localSlot x) (resReg i)]
  else [movRM RCX (slot R15 (tResultOffset table i));movMR (localSlot x) RCX].
Lemma storeRes_factor table x xs i : storeRes table (x::xs) i=storeResultOne table x i++storeRes table xs (i+1).
Proof. reflexivity. Qed.
Theorem storeResultOne_correct c d x i v : ResultAt c d i v ->
  (exists old,load 8 (dmem d) (addr d (localSlot x))=Some old) ->
  Triple (storeResultOne (tab c) x i) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RCX) d (addr d (localSlot x)) v t).
Proof.
  intros Value Owned; unfold storeResultOne,ResultAt in *; destruct (i<?maxRes)%nat eqn:Small.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store with (value:=v);
      [reflexivity|cbn [operandValue]; rewrite Value; reflexivity|exact Owned]].
    intros t Store; eapply word_store_weaken with (A:=fun _=>False); [intros r Impossible; contradiction|exact Store].
  - change (Triple ([movRM RCX (slot R15 (tResultOffset (tab c) i))]++[movMR (localSlot x) RCX]) (fun t=>t=d)
      (fun t=>WordStoreResult (oneReg RCX) d (addr d (localSlot x)) v t)).
    eapply triple_bind; [eapply move_operand_reg with (v:=v); change (option_map W (load 8 (dmem d) (resultAddr c d i))=Some v);
      rewrite Value; cbn [option_map]; rewrite W_U; reflexivity|].
    intros ds V; eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store with (value:=v) (target:=addr d (localSlot x));
      [|cbn [operandValue]; rewrite (rv_value V); reflexivity|rewrite (rf_memory (rv_frame V)); exact Owned]].
    + intros t Store; eapply word_store_weaken with (A:=regUnion (oneReg RCX) (fun _=>False));
        [intros r [R|Impossible]; [exact R|contradiction]|eapply word_store_after_frame; [exact (rv_frame V)|exact Store]].
    + eapply addr_regFrame; [exact (rv_frame V)|split; [unfold oneReg; discriminate|exact I]].
Qed.
Lemma result_store_assignment c d t x v : allocation c=[] -> WordStoreResult (oneReg RCX) d (addr d (localSlot x)) v t ->
  AssignmentResult c x (AguaL.Const (W 0)) d v t.
Proof.
  intros Empty Store; assert (Alloc : lookupAlloc x (allocation c)=None) by (rewrite Empty; reflexivity).
  constructor.
  - eapply full_weaken; [| |exact (word_store_frame Store)].
    + intros r Eq; left; right; left; unfold oneReg in Eq; subst r; unfold scratch; auto.
    + intros q Q; right; unfold localRegion; rewrite Alloc; exact Q.
  - unfold localValue,localRM; rewrite Alloc.
    assert (Addr : addr t (localSlot x)=addr d (localSlot x)).
    { unfold localSlot,slot,addr; cbn [base index displacement]; rewrite (full_regs (word_store_frame Store) RSP ltac:(unfold oneReg; discriminate)); reflexivity. }
    change (option_map W (load 8 (dmem t) (addr t (localSlot x)))=Some v).
    rewrite Addr,(word_store_memory Store),load_store_word; cbn [option_map]; rewrite W_U; reflexivity.
Qed.
Print Assumptions storeResultOne_correct.
End AguaLStoreResultStep.
