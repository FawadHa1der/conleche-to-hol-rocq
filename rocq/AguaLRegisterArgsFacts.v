(** Finite register separation for the register-argument ABI. As in the
    pinned sim_regArgs theorem, the calling context has no register locals
    and no cached tier. This is a compiler-context condition, not a code axiom. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import X64 X64Parse X64Frames X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLGen AguaLGenObserve AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement.
Import ListNotations X64 X64Parse X64Frames X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLGen AguaLGenObserve AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement.
Set Implicit Arguments.
Module AguaLRegisterArgsFacts.
Lemma readsReg_empty r e : readsReg [] r e=false.
Proof. induction e; cbn [readsReg lookupAlloc]; rewrite ?IHe,?IHe1,?IHe2; reflexivity. Qed.
Lemma without_not_member r fr : ~In r (without r fr).
Proof.
  unfold without; rewrite filter_In; intros [_ H]; unfold regEq in H;
    destruct (reg_eq_dec r r); discriminate || congruence.
Qed.
Lemma without_distinct r fr : NoDup fr -> NoDup (r::without r fr).
Proof. intro ND; constructor; [apply without_not_member|apply NoDup_filter,ND]. Qed.
Lemma empty_allocation_safe c e A : allocation c=[] -> ~A RSP -> ~A R15 -> RegSafe (exprContext c) e A.
Proof.
  intros Empty SP Table; induction e; cbn [RegSafe]; try exact IHe; try (split; [exact IHe1|exact IHe2]);
    intros o O; cbn [leafOperand simpleOp leafContext exprContext AguaLCompileExpr.alloc AguaLCompilerLeaf.allocation] in O;
    try rewrite Empty in O; cbn [lookupAlloc] in O; inversion O; subst o;
    cbn [OperandFree AddressFree slot base index]; auto.
  all: unfold AddressFree; cbn [slot base index]; auto.
Qed.
Definition argumentRegs rs fr r := In r rs \/ In r fr \/ scratch r.
Lemma argument_regs_head r rs fr q : AguaLValueRefinement.AguaLValueRefinement.valueRegs r (without r fr) q ->
  argumentRegs (r::rs) fr q.
Proof. intros [[Eq|Member]|Scratch]; [left; now left|right; left; eapply without_member,Member|right; right; exact Scratch]. Qed.
Lemma argument_regs_tail r rs fr q : argumentRegs rs (without r fr) q -> argumentRegs (r::rs) fr q.
Proof. intros [InRs|[InFr|Scratch]]; [left; now right|right; left; eapply without_member,InFr|right; right; exact Scratch]. Qed.
Lemma argument_saved_free r rs fr : NoDup (r::rs) -> ~scratch r -> ~argumentRegs rs (without r fr) r.
Proof. intros ND Scratch [InRs|[InFr|S]]; [inversion ND; contradiction|exact (@without_not_member r fr InFr)|contradiction]. Qed.
End AguaLRegisterArgsFacts.
