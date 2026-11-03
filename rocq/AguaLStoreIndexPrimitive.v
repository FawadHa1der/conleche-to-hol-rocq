(** Exact indexed word-store suffixes. Effective addresses are reduced using
    the actual register update and fixed-width address computation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenReadPrimitive AguaLWordStorePrimitive AguaLStoreGuards.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenReadPrimitive AguaLWordStorePrimitive AguaLStoreGuards.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLStoreIndexPrimitive.
Lemma store_offset_address d r bp k : addr (setReg d r bp) (slot r k)=W (U bp+k).
Proof. unfold addr,slot; cbn [base index displacement regs setReg]; rewrite putReg_same,Z.add_0_r; reflexivity. Qed.
Lemma store_index_address d r idx bp : idx<>r ->
  addr (setReg d r bp) (Addr r (Some (idx,Sc8)) 0)=W (U bp+8*U (regs d idx)).
Proof.
  intro Different; unfold addr; cbn [base index displacement regs setReg scaleZ];
    rewrite putReg_same,putReg_other by exact Different; rewrite Z.add_0_r; reflexivity.
Qed.
Definition indexedStore ck idx temp ln bs src :=
  checkReg ck idx ln++[movRM temp bs;Instruction (Mov64 (Mem (Addr temp (Some (idx,Sc8)) 0)) src)].
Theorem indexed_store_correct ck idx temp ln bs src d n bp value : idx<>temp ->
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> U (regs d idx)<n ->
  load 8 (dmem d) (addr d bs)=Some (U bp) -> operandValue d src=Some value ->
  OperandFree (oneReg temp) src ->
  (exists old,load 8 (dmem d) (W (U bp+8*U (regs d idx)))=Some old) ->
  Triple (indexedStore ck idx temp ln bs src) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg temp) d (W (U bp+8*U (regs d idx))) value t).
Proof.
  intros Different Len Fit Bound Base Value Free Owned; unfold indexedStore.
  eapply guard_base_store; [eapply checkReg_correct; eauto|exact Base|apply store_index_address,Different|exact Value|exact Free|exact Owned].
Qed.
Print Assumptions indexed_store_correct.
End AguaLStoreIndexPrimitive.
