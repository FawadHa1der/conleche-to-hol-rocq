(** A model's actual fresh-declaration construction, with preservation of
    existing lookups, values, closed readings, and constructor-rule laws. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend PlainRule.
Import ListNotations.
Set Implicit Arguments.
Module EnvironmentGrowth.
Section Growth.
Context {V : Type} `{ST : SetTheory V}.
Inductive Grows : Env -> (Name -> (Name -> nat) -> V) ->
                  Env -> (Name -> (Name -> nat) -> V) -> Prop :=
  | grows_refl : forall env cval, Grows env cval env cval
  | grows_step : forall env0 cval0 env cval ci value,
      Grows env0 cval0 env cval -> Env_find env (ci_name ci) = None ->
      Grows env0 cval0 (mkEnv (ci::env_consts env) (env_tables env))
        (extend_cval cval (ci_name ci) value).
Theorem grows_trans : forall env0 cv0 env1 cv1 env2 cv2,
  Grows env0 cv0 env1 cv1 -> Grows env1 cv1 env2 cv2 -> Grows env0 cv0 env2 cv2.
Proof. intros env0 cv0 env1 cv1 env2 cv2 h h'; induction h'; [exact h|econstructor; eauto]. Qed.
Theorem grows_find_value : forall env cv env' cv', Grows env cv env' cv' ->
  forall n ci, Env_find env n = Some ci ->
    Env_find env' n = Some ci /\ forall phi, cv' n phi = cv n phi.
Proof.
  intros env cv env' cv' hg; induction hg; intros n ci0 hf; [split; [exact hf|reflexivity]|].
  destruct (IHhg n ci0 hf) as [hfind hvalue].
  assert (hne : Name_eqb (ci_name ci) n = false).
  { destruct (Name_eqb (ci_name ci) n) eqn:he; [|reflexivity].
    apply Name_eqb_eq in he; subst n; rewrite H in hfind; discriminate. }
  split.
  - unfold Env_find; cbn [env_consts find_const]; rewrite hne; exact hfind.
  - intro phi; unfold extend_cval; rewrite hne; apply hvalue.
Qed.
Theorem grows_rule : forall env cv env' cv', Grows env cv env' cv' ->
  forall phi recTy ctorTy rhs rv ctv rhsv mI rP cP cF,
  PlainRule.Law cv env phi recTy ctorTy rhs rv ctv rhsv mI rP cP cF ->
  PlainRule.Law cv' env' phi recTy ctorTy rhs rv ctv rhsv mI rP cP cF.
Proof. intros env cv env' cv' hg; induction hg; intros; [assumption|eapply PlainRule.law_extend; eauto]. Qed.
Definition GrowingModel env (m : EnvModel env) env' :=
  {m' : EnvModel env' & Grows env (em_cval m) env' (em_cval m')}.
Definition growing_refl env (m : EnvModel env) : GrowingModel m env.
Proof. exists m; constructor. Defined.
Definition growing_chain env (m : EnvModel env) env1 (m1 : EnvModel env1) env2
  (h : Grows env (em_cval m) env1 (em_cval m1))
  (next : GrowingModel m1 env2) : GrowingModel m env2.
Proof. destruct next as [m2 h2]; exists m2; exact (grows_trans h h2). Defined.
End Growth.
End EnvironmentGrowth.
Print Assumptions EnvironmentGrowth.grows_rule.
