(** Exact retSafe/retFree selectors imply register separation for direct
    multi-value returns. Generator preconditions are derived from finite
    pool facts and the actual destination-conflict test. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64 X64Frames X64RegFrame AguaL AguaLGen AguaLGenObserve AguaLGenContract AguaLGenStoreValue
  AguaLCompileCond AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters AguaLRegisterArgsFacts AguaLResultRegisters.
Import ListNotations X64 X64Frames X64RegFrame AguaLGen AguaLGenObserve AguaLGenContract AguaLGenStoreValue
  AguaLCompileCond AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters AguaLRegisterArgsFacts AguaLResultRegisters.
Set Implicit Arguments.
Module AguaLDirectReturnFacts.
Lemma operandFree_union A B o : OperandFree A o -> OperandFree B o -> OperandFree (regUnion A B) o.
Proof.
  destruct o as [[r|a]|z]; cbn [OperandFree]; intros P Q; [unfold regUnion; tauto| |exact I].
  unfold AddressFree in *; destruct P as [PA PI],Q as [QA QI]; split; [unfold regUnion; tauto|].
  destruct (index a); [destruct p; unfold regUnion; tauto|exact I].
Qed.
Lemma regSafe_union ctx e A B : RegSafe ctx e A -> RegSafe ctx e B -> RegSafe ctx e (regUnion A B).
Proof.
  induction e; cbn [RegSafe]; intros P Q; try (intros o O; apply operandFree_union; [apply P,O|apply Q,O]);
    intuition (eauto).
Qed.
Lemma scratch_in_pool c r : scratch r -> In r (pool c).
Proof. intro S; unfold pool,registerPool; apply in_or_app; left; cbn [In]; unfold scratch in S; intuition congruence. Qed.
Lemma result_not_tier i : resReg i<>RSI.
Proof. do 5 (destruct i as [|i]; [cbn [resReg]; discriminate|]); cbn [resReg]; discriminate. Qed.
Lemma positive_result_nonscratch i : (1<=i<maxRes)%nat -> ~scratch (resReg i).
Proof. unfold maxRes; do 6 (destruct i as [|i]; [cbn [resReg]; unfold scratch; intros; intuition discriminate || lia|]); intros; lia. Qed.
Theorem pool_into_pre c w l d e r fr : PoolPre c w l d e (pool c) -> NoDup fr ->
  (forall q,In q fr -> In q (pool c)) -> r<>RSP -> r<>R15 -> r<>RSI -> IntoPre c w l d e r (without r fr).
Proof.
  intros P ND Sub SP Table Tier; unfold IntoPre; destruct (readsReg (allocation c) r e) eqn:Reads.
  - assert (Subset : forall q,allowed RAX (without RAX (without r fr)) q -> In q (pool c)).
    { intros q [Eq|Q]; [subst q; apply scratch_in_pool; unfold scratch; auto|apply Sub; eapply without_member; eapply without_member,Q]. }
    constructor.
    + apply without_distinct,NoDup_filter,ND.
    + intro Q; exact (pool_table P (Subset R15 Q)).
    + intros x X Q; exact (pool_tier P X (Subset RSI Q)).
    + exact (pool_source P).
    + eapply regSafe_mono; [exact Subset|exact (pool_registers P)].
    + exact (pool_cache P).
    + exact (pool_relative P).
  - constructor.
    + apply without_distinct,ND.
    + intros [Eq|Q]; [congruence|apply (pool_table P),Sub; eapply without_member,Q].
    + intros x X [Eq|Q]; [congruence|apply (pool_tier P X),Sub; eapply without_member,Q].
    + exact (pool_source P).
    + eapply regSafe_mono with (B:=regUnion (oneReg r) (fun q=>In q (pool c))).
      * intros q [Eq|Q]; [left; unfold oneReg; symmetry; exact Eq|right; apply Sub; eapply without_member,Q].
      * apply regSafe_union; [apply readsReg_false_safe; assumption|exact (pool_registers P)].
    + exact (pool_cache P).
    + exact (pool_relative P).
Qed.
Lemma retSafe_head al first i e es : retSafe al first i (e::es)=true ->
  forall a,In a (first::es) -> readsReg al (resReg i) a=false.
Proof.
  cbn [retSafe]; rewrite andb_true_iff; intros [No _] a A; apply negb_true_iff in No.
  destruct (readsReg al (resReg i) a) eqn:R; [|reflexivity].
  assert (Yes : existsb (readsReg al (resReg i)) (first::es)=true) by (apply existsb_exists; exists a; auto).
  congruence.
Qed.
Lemma retSafe_rest al first i e es : retSafe al first i (e::es)=true -> retSafe al first (i+1) es=true.
Proof. cbn [retSafe]; rewrite andb_true_iff; tauto. Qed.
Lemma retFree_subset es : forall fr i q,In q (retFree fr i es) -> In q fr.
Proof. induction es; cbn [retFree]; intros fr i q Q; [exact Q|eapply without_member; eapply IHes,Q]. Qed.
Lemma retFree_distinct es : forall fr i,NoDup fr -> NoDup (retFree fr i es).
Proof. induction es; cbn [retFree]; intros fr i ND; [exact ND|apply IHes,NoDup_filter,ND]. Qed.
Lemma retFree_avoids es : forall fr i q,In q (retFree fr i es) -> forall j,(i<=j<i+List.length es)%nat -> q<>resReg j.
Proof.
  induction es as [|e es IH]; intros fr i q Q j J; [cbn [List.length] in J; lia|].
  cbn [retFree] in Q; destruct (Nat.eq_dec i j) as [Eq|Neq].
  - subst j; intro Eq; subst q; apply (@without_not_member (resReg i) fr); eapply retFree_subset,Q.
  - eapply IH; [exact Q|cbn [List.length] in J; lia].
Qed.
Print Assumptions pool_into_pre.
End AguaLDirectReturnFacts.
