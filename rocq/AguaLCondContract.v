(** Source-state invariant for all short-circuit conditions. Optimized and
    stack-fallback comparisons share finite observations and a mixed frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLHeapView AguaLTier AguaLExprFacts AguaLExprContract
  AguaLGen AguaLGenObserve AguaLGenContract AguaLFullObserve.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLHeapView AguaLTier AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLFullObserve.
Set Implicit Arguments.
Module AguaLCondContract.
Fixpoint FactsC ctx w l d condition := match condition with
  | AguaL.Compare op a b=>Facts ctx w l d (AguaL.CmpW op a b)
  | AguaL.CAnd a b | AguaL.COr a b=>FactsC ctx w l d a /\ FactsC ctx w l d b
  | AguaL.CNot a=>FactsC ctx w l d a end.
Fixpoint SafeC ctx w l d condition B := match condition with
  | AguaL.Compare op a b=>Safe ctx w l d (AguaL.CmpW op a b) B
  | AguaL.CAnd a b | AguaL.COr a b=>SafeC ctx w l d a B /\ SafeC ctx w l d b B
  | AguaL.CNot a=>SafeC ctx w l d a B end.
Fixpoint RegSafeC ctx condition A := match condition with
  | AguaL.Compare op a b=>RegSafe ctx (AguaL.CmpW op a b) A
  | AguaL.CAnd a b | AguaL.COr a b=>RegSafeC ctx a A /\ RegSafeC ctx b A
  | AguaL.CNot a=>RegSafeC ctx a A end.
Fixpoint LayoutsC ctx condition := match condition with
  | AguaL.Compare op a b=>Layouts ctx (AguaL.CmpW op a b)
  | AguaL.CAnd a b | AguaL.COr a b=>LayoutsC ctx a /\ LayoutsC ctx b
  | AguaL.CNot a=>LayoutsC ctx a end.
Definition regionOf c d condition k := tempRegion (regs d RSP) (localCount (core c)) k (tempsC condition).
Record Pre c w l d condition dst fr k budget : Prop := {
  pre_bound : (k+tempsC condition<=budget)%nat;
  pre_fit : (8*Z.of_nat (localCount (core c)+budget)<=wordModulus)%Z;
  pre_reserved : Reserves (regs d RSP) (localCount (core c)) budget d;
  pre_facts : FactsC (core c) w l d condition;
  pre_safe : SafeC (core c) w l d condition (regionOf c d condition k);
  pre_registers : RegSafeC (core c) condition (AguaLGenContract.allowed dst fr);
  pre_layouts : LayoutsC (core c) condition;
  pre_distinct : NoDup (dst::fr);
  pre_table_reg : ~AguaLGenContract.allowed dst fr R15;
  pre_stack_reg : ~AguaLGenContract.allowed dst fr RSP;
  pre_tier_reg : forall x,tierLocal (core c)=Some x -> ~AguaLGenContract.allowed dst fr RSI;
  pre_cached : CachedTier (core c) l d;
  pre_relative : AguaLGenContract.TableFacts c w d;
  pre_scratch : forall r,scratch r -> AguaLGenContract.allowed dst fr r
}.
Theorem factsC_full ctx w l condition d t A B : FullFrame A B d t -> ~A R15 ->
  RegSafeC ctx condition A -> FactsC ctx w l d condition -> SafeC ctx w l d condition B -> FactsC ctx w l t condition.
Proof.
  revert d t A B; induction condition; intros d t A B F T R H S; cbn [FactsC SafeC RegSafeC] in *;
    [eapply facts_fullFrame; eauto|intuition eauto|intuition eauto|eauto].
Qed.
Theorem safeC_full ctx w l condition d t A B M : FullFrame A B d t -> ~A R15 ->
  RegSafeC ctx condition A -> SafeC ctx w l d condition M -> SafeC ctx w l t condition M.
Proof.
  revert d t A B M; induction condition; intros d t A B M F T R H; cbn [SafeC RegSafeC] in *;
    [eapply safe_fullFrame; eauto|intuition eauto|intuition eauto|eauto].
Qed.
Theorem safeC_mono ctx w l d condition A B : (forall q,A q -> B q) ->
  SafeC ctx w l d condition B -> SafeC ctx w l d condition A.
Proof. intros AB; induction condition; cbn [SafeC]; [apply safe_mono,AB|tauto|tauto|auto]. Qed.
Theorem pre_child c w l d t condition child dst fr k budget :
  Pre c w l d condition dst fr k budget -> (tempsC child<=tempsC condition)%nat ->
  FactsC (core c) w l d child -> SafeC (core c) w l d child (regionOf c d condition k) ->
  RegSafeC (core c) child (AguaLGenContract.allowed dst fr) -> LayoutsC (core c) child ->
  FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d condition k) d t -> Keeps d t ->
  Pre c w l t child dst fr k budget.
Proof.
  intros P Count Facts Safe Regs Layout Frame Keep.
  assert (SP : regs t RSP=regs d RSP) by (apply (full_regs Frame), (pre_stack_reg P)).
  constructor.
  - pose proof (pre_bound P); lia.
  - exact (pre_fit P).
  - rewrite SP; eapply reserves_keeps; [exact (pre_reserved P)|exact Keep].
  - eapply factsC_full; [exact Frame|exact (pre_table_reg P)|exact Regs|exact Facts|exact Safe].
  - unfold regionOf; rewrite SP; eapply safeC_mono with (B:=regionOf c d condition k).
    + apply temp_mono; lia.
    + eapply safeC_full; [exact Frame|exact (pre_table_reg P)|exact Regs|exact Safe].
  - exact Regs.
  - exact Layout.
  - exact (pre_distinct P).
  - exact (pre_table_reg P).
  - exact (pre_stack_reg P).
  - exact (pre_tier_reg P).
  - intros x X; rewrite (full_regs Frame RSI (pre_tier_reg P X)); apply (pre_cached P),X.
  - exact (AguaLGenContract.tableFacts_frame (full_register_part Frame) (pre_table_reg P) (pre_relative P)).
  - exact (pre_scratch P).
Qed.
Theorem pre_initial_child c w l d condition child dst fr k budget :
  Pre c w l d condition dst fr k budget -> (tempsC child<=tempsC condition)%nat ->
  FactsC (core c) w l d child -> SafeC (core c) w l d child (regionOf c d condition k) ->
  RegSafeC (core c) child (AguaLGenContract.allowed dst fr) -> LayoutsC (core c) child ->
  Pre c w l d child dst fr k budget.
Proof. intros P N F S R L; eapply pre_child; eauto using full_refl,keeps_refl. Qed.
Theorem compare_expr_pre c w l d op a b dst fr k budget : Pre c w l d (AguaL.Compare op a b) dst fr k budget ->
  AguaLExprContract.Pre (core c) w l d (AguaL.CmpW op a b) k budget.
Proof.
  intro P; constructor; [exact (pre_bound P)|exact (pre_fit P)|exact (pre_reserved P)|exact (pre_facts P)|
    exact (pre_safe P)|exact (pre_layouts P)|exact (pre_cached P)].
Qed.
Theorem compare_gen_pre c w l d op a b dst fr k budget : Pre c w l d (AguaL.Compare op a b) dst fr k budget ->
  AguaLGenContract.Pre c w l d (AguaL.CmpW op a b) dst fr.
Proof.
  intro P; constructor; [exact (pre_distinct P)|exact (pre_table_reg P)|exact (pre_tier_reg P)|exact (pre_facts P)|
    exact (pre_registers P)|exact (pre_cached P)|exact (pre_relative P)].
Qed.
Print Assumptions pre_child.
End AguaLCondContract.
