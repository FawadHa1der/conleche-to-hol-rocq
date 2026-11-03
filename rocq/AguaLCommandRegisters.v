(** The register pool and destination-conflict test used by command lowering
    compute genuine register separation. These lemmas reduce helper contracts
    to finite source allocation facts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLGen AguaLCompileCond AguaLGenObserve AguaLCompileContext AguaLCompileValues.
Import ListNotations X64Words X64 X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLGen AguaLCompileCond AguaLGenObserve AguaLCompileContext AguaLCompileValues.
Set Implicit Arguments.
Module AguaLCommandRegisters.
Lemma lookupAlloc_member x al r : lookupAlloc x al=Some r -> In (x,r) al.
Proof.
  induction al as [|[y s] rest IH]; cbn [lookupAlloc]; [discriminate|].
  destruct (Nat.eqb x y) eqn:E; intro H.
  - apply Nat.eqb_eq in E; inversion H; subst; left; reflexivity.
  - right; apply IH,H.
Qed.
Theorem pool_distinct c : NoDup (pool c).
Proof.
  unfold pool,registerPool; apply NoDup_app.
  - repeat constructor; cbn; intuition congruence.
  - apply NoDup_filter; repeat constructor; cbn; intuition congruence.
  - intros r R F; apply filter_In in F; destruct F as [F _]; cbn in R,F; intuition congruence.
Qed.
Theorem pool_no_reserved c r : In r (pool c) -> r<>RSP /\ r<>RBP /\ r<>R14 /\ r<>R15.
Proof.
  unfold pool,registerPool; rewrite in_app_iff; intros [R|R].
  - cbn in R; intuition congruence.
  - apply filter_In in R; destruct R as [R _]; cbn in R; intuition congruence.
Qed.
Theorem pool_cached c x : tierVariable c=Some x -> ~In RSI (pool c).
Proof.
  intro Tier; unfold pool,registerPool; rewrite Tier,in_app_iff; intros [R|R]; [cbn in R; intuition discriminate|].
  apply filter_In in R; destruct R as [_ Keep]; cbn [regEq] in Keep; rewrite andb_false_r in Keep; discriminate.
Qed.
Theorem allocated_not_pool c x r : lookupAlloc x (allocation c)=Some r ->
  r<>RAX -> r<>RCX -> r<>RDX -> ~In r (pool c).
Proof.
  intros Alloc AX CX DX; unfold pool,registerPool; rewrite in_app_iff; intros [R|R]; [cbn in R; intuition congruence|].
  apply filter_In in R; destruct R as [_ Keep]; apply andb_true_iff in Keep; destruct Keep as [Keep _].
  apply negb_true_iff in Keep; assert (Present : existsb (fun xr=>regEq (snd xr) r) (allocation c)=true).
  { apply existsb_exists; exists (x,r); split; [eapply lookupAlloc_member,Alloc|cbn [snd]; unfold regEq; destruct (reg_eq_dec r r); congruence]. }
  congruence.
Qed.
Theorem readsReg_false_safe c e r : r<>RSP -> r<>R15 -> readsReg (allocation c) r e=false ->
  RegSafe (exprContext c) e (oneReg r).
Proof.
  intros SP Table; induction e; cbn [readsReg RegSafe]; intros Read;
    try (apply orb_false_iff in Read; destruct Read; split; [apply IHe1|apply IHe2]; assumption);
    try (apply IHe; exact Read).
  - intros o O; cbn [leafOperand] in O; inversion O; exact I.
  - intros o O; cbn [leafOperand simpleOp leafContext exprContext AguaLCompileExpr.alloc AguaLCompilerLeaf.allocation] in O.
    destruct (lookupAlloc n (allocation c)) as [s|] eqn:A.
    + inversion O; subst o; cbn [OperandFree oneReg]; unfold regEq in Read; destruct (reg_eq_dec s r); congruence.
    + inversion O; subst o; cbn [OperandFree AddressFree slot base index oneReg]; split; [change (RSP<>r); congruence|exact I].
  - intros o O; cbn [leafOperand simpleOp] in O; inversion O; subst o;
      cbn [OperandFree AddressFree slot base index oneReg]; split; [change (R15<>r); congruence|exact I].
  - intros o O; cbn [leafOperand simpleOp] in O; inversion O; subst o;
      cbn [OperandFree AddressFree slot base index oneReg]; split; [change (R15<>r); congruence|exact I].
  - intros o O; cbn [leafOperand simpleOp] in O; inversion O; subst o;
      cbn [OperandFree AddressFree slot base index oneReg]; split; [change (R15<>r); congruence|exact I].
Qed.
Print Assumptions readsReg_false_safe.
End AguaLCommandRegisters.
