(** Invariants for the actual register-stack generator. They assert source
    observations, a disjoint register pool and concrete table-relative bases;
    no field assumes generated-code behavior. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileExpr
  AguaLHeapView AguaLTier AguaLExprFacts AguaLGen AguaLGenObserve.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileExpr
  AguaLHeapView AguaLTier AguaLExprFacts AguaLGen AguaLGenObserve.
Set Implicit Arguments.
Module AguaLGenContract.
Definition allowed (dst : reg) fr r := In r (dst::fr).
Definition TableFacts c w d := forall a off,tableWords c a=Some off -> wordBase w a=descriptor d (Z.of_nat off).
Record Pre c w l d e dst fr : Prop := {
  pre_distinct : NoDup (dst::fr);
  pre_table_reg : ~allowed dst fr R15;
  pre_tier_reg : forall x,tierLocal (core c)=Some x -> ~allowed dst fr RSI;
  pre_source : Facts (core c) w l d e;
  pre_registers : RegSafe (core c) e (allowed dst fr);
  pre_tier : CachedTier (core c) l d;
  pre_relative : TableFacts c w d
}.
Definition Correct c w l e := forall dst fr d v code,
  gen c e dst fr=Some code -> AguaL.evalE e l=AguaL.Ok v -> Pre c w l d e dst fr ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst v).
Lemma tableFacts_frame c w d t A : RegFrame A d t -> ~A R15 -> TableFacts c w d -> TableFacts c w t.
Proof. intros F T P a off O; rewrite (descriptor_regFrame _ F T); apply P,O. Qed.
Theorem pre_child c w l d t e child dst fr r rs :
  Pre c w l d e dst fr -> NoDup (r::rs) ->
  (forall q,allowed r rs q -> allowed dst fr q) ->
  Facts (core c) w l d child -> RegSafe (core c) child (allowed dst fr) ->
  RegFrame (allowed dst fr) d t -> Pre c w l t child r rs.
Proof.
  intros P ND Sub F S R; destruct P as [ND0 T Ti _ _ Cache Rel]. constructor.
  - exact ND.
  - intro H; apply T,Sub,H.
  - intros x X H; apply (Ti x X),Sub,H.
  - eapply facts_regFrame; eauto.
  - eapply regSafe_mono; eauto.
  - intros x X; rewrite (rf_regs R RSI (Ti x X)); apply Cache,X.
  - eapply tableFacts_frame; eauto.
Qed.
Theorem pre_initial_child c w l d e child dst fr : Pre c w l d e dst fr ->
  Facts (core c) w l d child -> RegSafe (core c) child (allowed dst fr) -> Pre c w l d child dst fr.
Proof. intros P F S; eapply pre_child; eauto using pre_distinct,rf_refl. Qed.
Lemma frame_continue A B d t u : RegFrame A d t -> RegFrame B t u ->
  (forall r,B r -> A r) -> RegFrame A d u.
Proof.
  intros F G BA; eapply rf_weaken; [|eapply rf_trans; eauto]. unfold regUnion; intros r [H|H]; auto.
Qed.
Lemma one_allowed dst fr : forall r,oneReg dst r -> allowed dst fr r.
Proof. unfold oneReg,allowed; intros r E; subst r; now left. Qed.
Theorem triple_bind a b P Q R : Triple a P Q ->
  (forall d,Q d -> Triple b (fun t=>t=d) R) -> Triple (a++b) P R.
Proof.
  intros A B; eapply triple_app; [exact A|].
  intros p h k d K C H N; eapply B; [exact H|exact C|reflexivity|exact N].
Qed.
Print Assumptions pre_child.
End AguaLGenContract.
