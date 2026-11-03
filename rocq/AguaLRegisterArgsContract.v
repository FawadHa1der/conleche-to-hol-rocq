(** Source observations, finite pool separation, and spill ownership for
    register arguments. These invariants are preserved after each actual
    valInto block, including its optimized and stack fallback selectors. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLExprFacts AguaLExprContract AguaLGenObserve AguaLGenContract AguaLFullObserve
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters AguaLValueRefinement AguaLRegisterArgsFacts AguaLWordHeapStore.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLExprFacts AguaLGenObserve AguaLGenContract AguaLFullObserve
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters AguaLValueRefinement AguaLRegisterArgsFacts AguaLWordHeapStore.
Set Implicit Arguments.
Module AguaLRegisterArgsContract.
Definition regArgsMem c d es := tempRegion (regs d RSP) (localsCount c) 0 (tempsEs es).
Record RegArgsPre c w l d fr rs es budget : Prop := {
  rargs_allocation : allocation c=[];
  rargs_tier : tierVariable c=None;
  rargs_length : (List.length es<=List.length rs)%nat;
  rargs_distinct : NoDup rs;
  rargs_reserved : forall r,In r rs -> ~scratch r /\ r<>RSP /\ r<>R15;
  rargs_pool : forall r,In r fr -> In r (pool c);
  rargs_pool_distinct : NoDup fr;
  rargs_bound : (tempsEs es<=budget)%nat;
  rargs_fit : (8*Z.of_nat (localsCount c+budget)<=wordModulus)%Z;
  rargs_reserve : Reserves (regs d RSP) (localsCount c) budget d;
  rargs_facts : forall e,In e es -> Facts (exprContext c) w l d e;
  rargs_safe : forall e,In e es -> Safe (exprContext c) w l d e (regArgsMem c d es);
  rargs_layouts : forall e,In e es -> Layouts (exprContext c) e;
  rargs_relative : TableFacts (genContext c) w d
}.
Record RegArgsResult c d fr rs es vs t : Prop := {
  rargs_frame : FullFrame (argumentRegs rs fr) (regArgsMem c d es) d t;
  rargs_values : forall j v,nth_error vs j=Some v -> exists r,nth_error rs j=Some r /\ regs t r=v
}.
Lemma rargs_stack_free c w l d fr rs es budget : RegArgsPre c w l d fr rs es budget -> ~argumentRegs rs fr RSP.
Proof.
  intros P [Rs|[Fr|Scratch]].
  - destruct (rargs_reserved P RSP Rs) as [_ [Not _]]; apply Not; reflexivity.
  - destruct (@pool_no_reserved c RSP (rargs_pool P RSP Fr)) as [Not _]; apply Not; reflexivity.
  - unfold scratch in Scratch; intuition discriminate.
Qed.
Lemma rargs_table_free c w l d fr rs es budget : RegArgsPre c w l d fr rs es budget -> ~argumentRegs rs fr R15.
Proof.
  intros P [Rs|[Fr|Scratch]].
  - destruct (rargs_reserved P R15 Rs) as [_ [_ Not]]; apply Not; reflexivity.
  - destruct (@pool_no_reserved c R15 (rargs_pool P R15 Fr)) as [_ [_ [_ Not]]]; apply Not; reflexivity.
  - unfold scratch in Scratch; intuition discriminate.
Qed.
Lemma rargs_head_mem c d e es q : valueMem c d e q -> regArgsMem c d (e::es) q.
Proof. unfold valueMem,AguaLExprContract.footprint,regArgsMem; cbn [tempsEs localCount exprContext]; apply temp_mono; lia. Qed.
Lemma rargs_tail_mem c d e es q : regArgsMem c d es q -> regArgsMem c d (e::es) q.
Proof. unfold regArgsMem; cbn [tempsEs]; apply temp_mono; lia. Qed.
Theorem rargs_head_pre c w l d fr r rs e es budget : RegArgsPre c w l d fr (r::rs) (e::es) budget ->
  ValuePre c w l d e r (without r fr) budget.
Proof.
  intro P; split.
  - constructor.
    + pose proof (rargs_bound P); cbn [tempsEs] in H; lia.
    + exact (rargs_fit P).
    + exact (rargs_reserve P).
    + apply (rargs_facts P); now left.
    + eapply safe_mono; [apply rargs_head_mem|apply (rargs_safe P); now left].
    + apply (rargs_layouts P); now left.
    + intros x Tier; change (tierVariable c=Some x) in Tier; rewrite (rargs_tier P) in Tier; discriminate.
  - unfold IntoPre; rewrite (rargs_allocation P),readsReg_empty; constructor.
    + apply without_distinct,(rargs_pool_distinct P).
    + intro Q; apply (rargs_table_free P),argument_regs_head; left; exact Q.
    + intros x Tier; change (tierVariable c=Some x) in Tier; rewrite (rargs_tier P) in Tier; discriminate.
    + exact (rargs_facts P e (or_introl eq_refl)).
    + eapply empty_allocation_safe; [exact (rargs_allocation P)| |]; intro Q;
        [apply (rargs_stack_free P)|apply (rargs_table_free P)]; apply argument_regs_head; left; exact Q.
    + intros x Tier; change (tierVariable c=Some x) in Tier; rewrite (rargs_tier P) in Tier; discriminate.
    + exact (rargs_relative P).
Qed.
Lemma rargs_value_frame c w l d t fr r rs e es budget v :
  RegArgsPre c w l d fr (r::rs) (e::es) budget -> ValueResult c d e r (without r fr) t v ->
  FullFrame (argumentRegs (r::rs) fr) (regArgsMem c d (e::es)) d t.
Proof. intros P V; eapply full_weaken; [apply argument_regs_head|apply rargs_head_mem|exact (result_frame V)]. Qed.
Theorem rargs_tail_pre c w l d t fr r rs e es budget v :
  RegArgsPre c w l d fr (r::rs) (e::es) budget -> ValueResult c d e r (without r fr) t v -> Keeps d t ->
  RegArgsPre c w l t (without r fr) rs es budget.
Proof.
  intros P V K; pose proof (@rargs_value_frame c w l d t fr r rs e es budget v P V) as F.
  assert (SP : regs t RSP=regs d RSP) by (apply (full_regs F),(rargs_stack_free P)).
  constructor.
  - exact (rargs_allocation P).
  - exact (rargs_tier P).
  - pose proof (rargs_length P); cbn [List.length] in H; lia.
  - pose proof (rargs_distinct P) as ND; inversion ND; assumption.
  - intros q Q; apply (rargs_reserved P); now right.
  - intros q Q; apply (rargs_pool P); eapply without_member,Q.
  - apply NoDup_filter,(rargs_pool_distinct P).
  - pose proof (rargs_bound P); cbn [tempsEs] in H; lia.
  - exact (rargs_fit P).
  - rewrite SP; eapply reserves_keeps; [exact (rargs_reserve P)|exact K].
  - intros a A; eapply facts_fullFrame; [exact F|apply (rargs_table_free P)|
      eapply empty_allocation_safe; [exact (rargs_allocation P)|apply (rargs_stack_free P)|apply (rargs_table_free P)]|
      apply (rargs_facts P); now right|apply (rargs_safe P); now right].
  - intros a A; unfold regArgsMem; rewrite SP; eapply safe_mono; [apply rargs_tail_mem|].
    eapply safe_fullFrame with (B:=regArgsMem c d (e::es)); [exact F|apply (rargs_table_free P)|
      eapply empty_allocation_safe; [exact (rargs_allocation P)|apply (rargs_stack_free P)|apply (rargs_table_free P)]|
      apply (rargs_safe P); now right].
  - intros a A; apply (rargs_layouts P); now right.
  - intros a off Table; unfold TableFacts in *; rewrite (AguaLWordHeapStore.AguaLWordHeapStore.descriptor_full_frame _ F (rargs_table_free P)).
    apply (rargs_relative P),Table.
Qed.
Print Assumptions rargs_tail_pre.
End AguaLRegisterArgsContract.
