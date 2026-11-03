(** Finite invariants for the exact retRegs recursion. retSafe protects the
    first expression (evaluated last) and every remaining expression; the
    register pool and all source observations are ordinary data predicates. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLExprFacts AguaLExprContract AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement AguaLResultRegisters AguaLDirectReturnFacts AguaLReturnObservations.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLExprFacts AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement AguaLResultRegisters AguaLDirectReturnFacts AguaLReturnObservations.
Set Implicit Arguments.
Module AguaLDirectReturnContract.
Definition directMemory c d budget := tempRegion (regs d RSP) (localsCount c) 0 budget.
Record DirectPre c w l d first es fr i budget : Prop := {
  direct_start : (1<=i)%nat;
  direct_count : (i+List.length es<=maxRes)%nat;
  direct_distinct : NoDup fr;
  direct_subset : forall r,In r fr -> In r (pool c);
  direct_fit : (8*Z.of_nat (localsCount c+budget)<=wordModulus)%Z;
  direct_reserve : Reserves (regs d RSP) (localsCount c) budget d;
  direct_pool : forall e,In e (first::es) -> PoolPre c w l d e (pool c);
  direct_safe : forall e,In e (first::es) -> Safe (exprContext c) w l d e (directMemory c d budget);
  direct_layout : forall e,In e (first::es) -> Layouts (exprContext c) e;
  direct_temps : (tempsEs (first::es)<=budget)%nat;
  direct_selector : retSafe (allocation c) first i es=true
}.
Definition directRegisters i (es : list AguaL.expr) fr := regUnion (resultRegs i (List.length es)) (regUnion (fun r=>In r fr) scratch).
Record DirectResult c w l d first es fr i budget vs t : Prop := {
  direct_frame : FullFrame (directRegisters i es fr) (directMemory c d (tempsEs es)) d t;
  direct_finished : DirectPre c w l t first [] (retFree fr i es) (i+List.length es) budget;
  direct_values : forall j v,nth_error vs j=Some v -> regs t (resReg (i+j))=v
}.
Lemma tempsEs_member es e : In e es -> (tempsE e<=tempsEs es)%nat.
Proof.
  induction es as [|a es IH]; cbn [In tempsEs]; [tauto|]. intros [Eq|E]; [subst a; lia|specialize (IH E); lia].
Qed.
Lemma direct_expr_pre c w l d first es fr i budget e : DirectPre c w l d first es fr i budget -> In e (first::es) ->
  AguaLExprContract.Pre (exprContext c) w l d e 0 budget.
Proof.
  intros P E; constructor.
  - pose proof (@tempsEs_member (first::es) e E); pose proof (direct_temps P); lia.
  - exact (direct_fit P).
  - exact (direct_reserve P).
  - exact (pool_source (direct_pool P E)).
  - eapply safe_mono; [|exact (direct_safe P E)].
    unfold AguaLExprContract.footprint,directMemory; cbn [localCount exprContext]; apply temp_mono; [lia|].
    pose proof (@tempsEs_member (first::es) e E); pose proof (direct_temps P); lia.
  - exact (direct_layout P E).
  - exact (pool_cache (direct_pool P E)).
Qed.
Lemma direct_head_pre c w l d first e es fr i budget : DirectPre c w l d first (e::es) fr i budget ->
  ValuePre c w l d e (resReg i) (without (resReg i) fr) budget.
Proof.
  intro P; split; [eapply direct_expr_pre; [exact P|right; now left]|].
  eapply pool_into_pre; [apply (direct_pool P); right; now left|exact (direct_distinct P)|exact (direct_subset P)|
    exact (proj1 (resReg_reserved i))|exact (proj1 (proj2 (resReg_reserved i)))|apply result_not_tier].
Qed.
Lemma direct_head_frame c w l d t first e es fr i budget v : DirectPre c w l d first (e::es) fr i budget ->
  ValueResult c d e (resReg i) (without (resReg i) fr) t v ->
  FullFrame (returnValueRegs c (resReg i)) (directMemory c d budget) d t.
Proof.
  intros P V; eapply full_weaken; [| |exact (result_frame V)].
  - intros r [[Eq|R]|S]; [left; unfold oneReg; symmetry; exact Eq|
      right; apply (direct_subset P); eapply without_member,R|right; apply scratch_in_pool,S].
  - unfold valueMem,AguaLExprContract.footprint,directMemory; cbn [localCount exprContext]; apply temp_mono; [lia|].
    pose proof (direct_temps P); cbn [tempsEs] in H; lia.
Qed.
Theorem direct_tail_pre c w l d t first e es fr i budget v : DirectPre c w l d first (e::es) fr i budget ->
  ValueResult c d e (resReg i) (without (resReg i) fr) t v -> Keeps d t ->
  DirectPre c w l t first es (without (resReg i) fr) (i+1) budget.
Proof.
  intros P V K; pose proof (@direct_head_frame c w l d t first e es fr i budget v P V) as F.
  destruct (resReg_reserved i) as [SP [Table _]].
  assert (Stack : regs t RSP=regs d RSP) by (apply (full_regs F),return_value_stack,SP).
  assert (Member : forall a,In a (first::es) -> In a (first::e::es)).
  { intros a [Eq|A]; [now left|right; now right]. }
  assert (Reads : forall a,In a (first::es) -> readsReg (allocation c) (resReg i) a=false).
  { eapply retSafe_head; exact (direct_selector P). }
  constructor.
  - pose proof (direct_start P); lia.
  - pose proof (direct_count P); cbn [List.length] in H; lia.
  - apply NoDup_filter,(direct_distinct P).
  - intros r R; apply (direct_subset P); eapply without_member,R.
  - exact (direct_fit P).
  - rewrite Stack; eapply reserves_keeps; [exact (direct_reserve P)|exact K].
  - intros a A; eapply poolPre_returnFrame; [exact (direct_pool P (Member a A))|exact SP|exact Table|apply result_not_tier|
      apply Reads,A|exact (direct_safe P (Member a A))|exact F].
  - intros a A; unfold directMemory; rewrite Stack; eapply safe_returnFrame;
      [exact (direct_pool P (Member a A))|exact SP|exact Table|apply Reads,A|exact (direct_safe P (Member a A))|exact F].
  - intros a A; apply (direct_layout P),Member,A.
  - pose proof (direct_temps P); cbn [tempsEs] in H|-*; lia.
  - eapply retSafe_rest; exact (direct_selector P).
Qed.
Print Assumptions direct_tail_pre.
End AguaLDirectReturnContract.
