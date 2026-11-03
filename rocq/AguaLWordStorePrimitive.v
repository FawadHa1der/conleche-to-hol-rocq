(** Concrete word stores with immediate/register operands and a loaded array
    base. Operand preservation follows from register separation, and the
    postcondition names the actual eight-byte memory update. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame X64StoreValues
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame X64StoreValues
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract.
Set Implicit Arguments.
Module AguaLWordStorePrimitive.
Record WordStoreResult A d target value t : Prop := {
  word_store_frame : FullFrame A (region target 8) d t;
  word_store_memory : dmem t=store 8 (dmem d) target (U value)
}.
Theorem direct_word_store a src d target value : addr d a=target -> operandValue d src=Some value ->
  (exists old,load 8 (dmem d) target=Some old) ->
  Triple [Instruction (Mov64 (Mem a) src)] (fun t=>t=d) (fun t=>WordStoreResult (fun _=>False) d target value t).
Proof.
  intros Addr Value Owned; eapply triple_weaken with (Q:=fun t=>t=storedValue 8 d a value);
    [intros t Eq; exact Eq| |apply word_store_exact; [exact Value|rewrite Addr; exact Owned]].
  intros t Eq; subst t; constructor.
  - rewrite <-Addr; apply store_value_frame.
  - unfold storedValue; cbn [dmem setMem]; rewrite Addr; reflexivity.
Qed.
Theorem base_word_store r bs a src d bp target value :
  load 8 (dmem d) (addr d bs)=Some (U bp) -> addr (setReg d r bp) a=target ->
  operandValue d src=Some value -> OperandFree (oneReg r) src ->
  (exists old,load 8 (dmem d) target=Some old) ->
  Triple [movRM r bs;Instruction (Mov64 (Mem a) src)] (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg r) d target value t).
Proof.
  intros Base Addr Value Free Owned.
  change (Triple ([movRM r bs]++[Instruction (Mov64 (Mem a) src)]) (fun t=>t=d) (fun t=>WordStoreResult (oneReg r) d target value t)).
  eapply triple_bind with (Q:=fun t=>t=setReg d r bp).
  - eapply triple_weaken with (P:=fun t=>load 8 (dmem t) (addr t bs)=Some (U bp) /\ setReg t r (W (U bp))=setReg d r bp)
      (Q:=fun t=>t=setReg d r bp).
    + intros t Eq; subst t; split; [exact Base|rewrite W_U; reflexivity].
    + intros t Eq; exact Eq.
    + exact (@triple_movRM r bs (U bp) (fun t=>t=setReg d r bp)).
  - intros mid Eq; subst mid; eapply triple_weaken with (Q:=fun t=>WordStoreResult (fun _=>False) (setReg d r bp) target value t);
      [intros t Eq; exact Eq| |eapply direct_word_store; [exact Addr| |exact Owned]].
    + intros t Store; constructor.
      * eapply full_trans_same; [apply full_from_register,rf_reg|].
        eapply full_weaken with (A:=fun _=>False); [intros r' Impossible; contradiction|intros q Q; exact Q|exact (word_store_frame Store)].
      * exact (word_store_memory Store).
    + rewrite (operand_regFrame src (rf_reg d r bp) Free); exact Value.
Qed.
Lemma word_store_weaken A B d target value t : (forall r,A r -> B r) ->
  WordStoreResult A d target value t -> WordStoreResult B d target value t.
Proof. intros AB [Frame Memory]; constructor; [eapply full_weaken; [exact AB|intros q Q; exact Q|exact Frame]|exact Memory]. Qed.
Lemma word_store_after_frame A B d mid t target value : RegFrame A d mid -> WordStoreResult B mid target value t ->
  WordStoreResult (regUnion A B) d target value t.
Proof.
  intros Frame Store; constructor.
  - eapply full_trans_same.
    + apply full_from_register; eapply rf_weaken; [intros r R; left; exact R|exact Frame].
    + eapply full_weaken; [intros r R; right; exact R|intros q Q; exact Q|exact (word_store_frame Store)].
  - rewrite (word_store_memory Store),(rf_memory Frame); reflexivity.
Qed.
Print Assumptions base_word_store.
End AguaLWordStorePrimitive.
