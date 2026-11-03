(** Composing actual comparison-only bounds guards with word stores. The
    guard preserves all operands and effective addresses, and the resulting
    memory effect is exactly the concrete store already proved. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame AguaLOperands AguaLCompileExpr
  AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLWordStorePrimitive.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame AguaLOperands AguaLCompileExpr
  AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLWordStorePrimitive.
Set Implicit Arguments.
Module AguaLStoreGuards.
Lemma operand_free_none o : OperandFree noRegs o.
Proof. destruct o as [[r|a]|z]; cbn [OperandFree]; [unfold noRegs; tauto|apply addressFree_none|exact I]. Qed.
Lemma regFrame_same_update A d t r v : RegFrame A d t -> RegFrame A (setReg d r v) (setReg t r v).
Proof.
  intros F; constructor; [|exact (rf_memory F)|exact (rf_zmms F)].
  intros q Not; cbn [regs setReg]; destruct (reg_eq_dec q r) as [Eq|Neq].
  - subst q; rewrite !putReg_same; reflexivity.
  - rewrite !putReg_other by exact Neq; apply (rf_regs F q Not).
Qed.
Theorem guard_base_store guard r bs a src d bp target value :
  Triple guard (fun t=>t=d) (fun t=>RegFrame noRegs d t) ->
  load 8 (dmem d) (addr d bs)=Some (U bp) -> addr (setReg d r bp) a=target ->
  operandValue d src=Some value -> OperandFree (oneReg r) src ->
  (exists old,load 8 (dmem d) target=Some old) ->
  Triple (guard++[movRM r bs;Instruction (Mov64 (Mem a) src)]) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg r) d target value t).
Proof.
  intros Guard Base Addr Value Free Owned; eapply triple_bind; [exact Guard|].
  intros mid F; eapply triple_weaken with (Q:=fun t=>WordStoreResult (oneReg r) mid target value t);
    [intros t Eq; exact Eq| |].
  - intros out Store; eapply word_store_weaken with (A:=regUnion noRegs (oneReg r));
      [intros q [Impossible|Q]; [contradiction|exact Q]|eapply word_store_after_frame; eauto].
  - eapply base_word_store with (bp:=bp).
    + rewrite (rf_memory F),(addr_noRegs bs F); exact Base.
    + rewrite (addr_noRegs a (regFrame_same_update r bp F)); exact Addr.
    + rewrite (operand_regFrame src F (operand_free_none src)); exact Value.
    + exact Free.
    + rewrite (rf_memory F); exact Owned.
Qed.
Theorem guard_direct_store guard a src d target value :
  Triple guard (fun t=>t=d) (fun t=>RegFrame noRegs d t) ->
  addr d a=target -> operandValue d src=Some value ->
  (exists old,load 8 (dmem d) target=Some old) ->
  Triple (guard++[Instruction (Mov64 (Mem a) src)]) (fun t=>t=d)
    (fun t=>WordStoreResult noRegs d target value t).
Proof.
  intros Guard Addr Value Owned; eapply triple_bind; [exact Guard|].
  intros mid F; eapply triple_weaken with (Q:=fun t=>WordStoreResult (fun _=>False) mid target value t);
    [intros t Eq; exact Eq| |].
  - intros out Store; eapply word_store_weaken with (A:=regUnion noRegs (fun _=>False));
      [intros q [Impossible|Impossible]; contradiction|eapply word_store_after_frame; eauto].
  - apply direct_word_store.
    + rewrite (addr_noRegs a F); exact Addr.
    + rewrite (operand_regFrame src F (operand_free_none src)); exact Value.
    + rewrite (rf_memory F); exact Owned.
Qed.
Print Assumptions guard_base_store.
End AguaLStoreGuards.
