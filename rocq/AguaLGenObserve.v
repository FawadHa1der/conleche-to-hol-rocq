(** Finite source observations preserved by a register-stack computation.
    Register safety depends on the registers actually read by source leaves;
    array data stays unchanged because generated expressions never store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64RegFrame AguaL AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier
  AguaLExprFacts.
Import X64Words X64 X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts.
Set Implicit Arguments.
Module AguaLGenObserve.
Definition AddressFree (A : reg -> Prop) a := ~A (base a) /\
  match index a with None=>True | Some (r,_)=>~A r end.
Definition OperandFree A o := match o with
  | Imm _=>True | RM (Reg r)=>~A r | RM (Mem a)=>AddressFree A a end.
Definition LeafFree ctx e A := forall o,leafOperand (leafContext ctx) e=Some o -> OperandFree A o.
Fixpoint RegSafe ctx e A := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>RegSafe ctx a A /\ RegSafe ctx b A
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>RegSafe ctx i A
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>RegSafe ctx t A /\ RegSafe ctx i A
  | AguaL.Len64T _ t=>RegSafe ctx t A
  | _=>LeafFree ctx e A end.
Lemma addr_regFrame A d t a : RegFrame A d t -> AddressFree A a -> addr t a=addr d a.
Proof.
  intros F [B I]; unfold addr; rewrite (rf_regs F _ B).
  destruct (index a) as [[r scale]|]; [rewrite (rf_regs F _ I)|]; reflexivity.
Qed.
Lemma operand_regFrame A d t o : RegFrame A d t -> OperandFree A o -> operandValue t o=operandValue d o.
Proof.
  intros F O; destruct o as [[r|a]|z]; cbn [OperandFree operandValue] in *; try reflexivity.
  - rewrite (rf_regs F _ O); reflexivity.
  - rewrite (rf_memory F),(addr_regFrame F O); reflexivity.
Qed.
Lemma leafFacts_regFrame ctx l d t e A : RegFrame A d t -> LeafFree ctx e A ->
  LeafFacts ctx l d e -> LeafFacts ctx l t e.
Proof.
  intros R S F v E; destruct (F v E) as [o [O V]]; exists o; split; [exact O|].
  rewrite (operand_regFrame o R (S _ O)); exact V.
Qed.
Lemma descriptor_regFrame A d t off : RegFrame A d t -> ~A R15 -> descriptor t off=descriptor d off.
Proof.
  intros F T; unfold descriptor; eapply addr_regFrame; [exact F|]. split; [exact T|exact I].
Qed.
Lemma byteFacts_regFrame ctx w l d t a A : RegFrame A d t -> ~A R15 ->
  ByteFacts ctx w l d a -> ByteFacts ctx w l t a.
Proof.
  intros F T [Fit Len Base Data]; constructor; [exact Fit| | |]; rewrite (rf_memory F).
  - rewrite (descriptor_regFrame _ F T); exact Len.
  - rewrite (descriptor_regFrame _ F T); exact Base.
  - exact Data.
Qed.
Lemma wordFacts_regFrame ctx w l d t a A : RegFrame A d t -> ~A R15 ->
  WordFacts ctx w l d a -> WordFacts ctx w l t a.
Proof.
  intros F T [Fit Len Half Base Data]; constructor; [exact Fit| | | |]; rewrite (rf_memory F).
  - rewrite (descriptor_regFrame _ F T); exact Len.
  - rewrite (descriptor_regFrame _ F T); exact Half.
  - rewrite (descriptor_regFrame _ F T); exact Base.
  - exact Data.
Qed.
Lemma romFacts_regFrame ctx d t xs A : RegFrame A d t -> ~A R15 -> RomFacts ctx d xs -> RomFacts ctx t xs.
Proof. intros F T [N R]; split; [exact N|]; rewrite (rf_memory F),(descriptor_regFrame _ F T); exact R. Qed.
Lemma sourceFacts_regFrame ctx w l d t s A : RegFrame A d t -> ~A R15 ->
  SourceFacts ctx w l d s -> SourceFacts ctx w l t s.
Proof. destruct s; [apply byteFacts_regFrame|apply romFacts_regFrame]. Qed.
Lemma selectedFacts_regFrame ctx w l d t a e A : RegFrame A d t -> ~A R15 ->
  SelectedFacts ctx w l d a e -> SelectedFacts ctx w l t a e.
Proof. intros F T; unfold SelectedFacts; destruct (AguaL.evalE e l); [apply (wordFacts_regFrame F T)|auto]. Qed.
Theorem facts_regFrame ctx w l e d t A : RegFrame A d t -> ~A R15 ->
  RegSafe ctx e A -> Facts ctx w l d e -> Facts ctx w l t e.
Proof.
  revert d t A; induction e; intros d t A F T S H; cbn [Facts RegSafe] in *;
    try (eapply leafFacts_regFrame; eauto);
    intuition (eauto using byteFacts_regFrame,wordFacts_regFrame,romFacts_regFrame,
      sourceFacts_regFrame,selectedFacts_regFrame).
Qed.
Lemma operandFree_mono A B o : (forall r,A r -> B r) -> OperandFree B o -> OperandFree A o.
Proof.
  intros AB F; destruct o as [[r|a]|z]; cbn [OperandFree] in *; [auto| |auto].
  destruct F as [Base Index]; split; [auto|]. destruct (index a) as [[r sc]|]; auto.
Qed.
Theorem regSafe_mono ctx e A B : (forall r,A r -> B r) -> RegSafe ctx e B -> RegSafe ctx e A.
Proof.
  intro AB; induction e; cbn [RegSafe]; intro H;
    try (intros o O; eapply operandFree_mono; [exact AB|apply H,O]); tauto.
Qed.
Lemma cachedTier_regFrame ctx l d t A : RegFrame A d t -> ~A RSI -> CachedTier ctx l d -> CachedTier ctx l t.
Proof. intros F S C x X; rewrite (rf_regs F _ S); apply C,X. Qed.
Print Assumptions facts_regFrame.
End AguaLGenObserve.
