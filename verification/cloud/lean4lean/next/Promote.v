(** A finite declarative theory with a successor operation on selectors.
    Only the typing and closedness of the two equations are required
    by VEnvWF. This construction makes no admission claim. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StrengthClosed GenericRank Spectrum SelectorTheory StratClosed SparseFamily.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition c := NameNum NameAnon 61%N.
Definition alpha := VLParam 0.
Definition promote_type v := VForallE (projection_type v) (vlift (projection_type (VLSucc v))).
Definition signature := Build_VConstant 1 (promote_type alpha).
Definition rule i := Build_VDefEq 1
  (VApp (VConst c [alpha]) (projection alpha i))
  (projection (VLSucc alpha) i) (projection_type (VLSucc alpha)).
Definition with_const := Build_VEnv
  (fun a => if name_eqb a c then Some signature else None)
  (fun _ => False).
Definition with_one := venv_add_defeq with_const (rule 1).
Definition E := venv_add_defeq with_one (rule 0).

Lemma introduce : venv_add_const venv_empty c signature = Some with_const.
Proof. reflexivity. Qed.

Lemma lookup a ci : venv_constants E a = Some ci <-> a = c /\ ci = signature.
Proof.
  change ((if name_eqb a c then Some signature else None) = Some ci <-> a = c /\ ci = signature).
  split.
  - destruct (name_eqb a c) eqn:e; [|discriminate].
    injection 1 as <-. exact (conj (name_eqb_eq _ _ e) eq_refl).
  - intros [-> ->]. reflexivity.
Qed.

Lemma rules d : venv_defeqs E d <-> d = rule 0 \/ d = rule 1.
Proof. change (d = rule 0 \/ d = rule 1 \/ False <-> d = rule 0 \/ d = rule 1). tauto. Qed.

Lemma inventory : SparseFamily.inventory E [rule 0; rule 1].
Proof. intro d. rewrite rules. cbn. intuition congruence. Qed.

Lemma selector_typed env W v i :
  vlevel_wf W v -> i <= 1 -> VHasType env W [] (projection v i) (projection_type v).
Proof.
  intros lv small. destruct (selector_at_wf env lv) as [p [q _]].
  destruct i as [|[|k]]; [exact q|exact p|lia].
Qed.

Lemma signature_wf : VConstantWF venv_empty signature.
Proof.
  pose proof (@selector_typed venv_empty 1 alpha 0 (Nat.lt_0_succ 0) (Nat.le_0_l 1)) as f.
  pose proof (@selector_typed venv_empty 1 (VLSucc alpha) 0 (Nat.lt_0_succ 0) (Nat.le_0_l 1)) as g.
  destruct (@VIsDefEq_isType venv_empty 1 [] _ _ _ VEnvWF_empty I f) as [u a].
  destruct (@VIsDefEq_isType venv_empty 1 [] _ _ _ VEnvWF_empty I g) as [v b].
  split.
  - exists (VLIMax u v).
    exact (VHasType_forallE a (@VHasType_weak0 venv_empty 1 [projection_type alpha]
      _ _ (VEnvWF_closed VEnvWF_empty) b)).
  - cbn. repeat split; lia.
Qed.

Lemma with_const_wf : VEnvWF with_const.
Proof. exact (@VEnvWF_add_const venv_empty c signature with_const VEnvWF_empty signature_wf introduce). Qed.

Lemma promote_typed env W v :
  venv_constants env c = Some signature -> vlevel_wf W v ->
  VHasType env W [] (VConst c [v]) (promote_type v).
Proof.
  intros h lv.
  exact (@VHasType_const env W [] c signature [v] h (Forall_cons v lv (Forall_nil _)) eq_refl).
Qed.

Lemma rule_wf i : i <= 1 -> VDefEqWF with_const (rule i).
Proof.
  intro small.
  pose proof (@promote_typed with_const 1 alpha eq_refl (Nat.lt_0_succ 0)) as f.
  pose proof (@selector_typed with_const 1 alpha i (Nat.lt_0_succ 0) small) as x.
  split; [exact (VHasType_app f x)|].
  split; [exact (@selector_typed with_const 1 (VLSucc alpha) i (Nat.lt_0_succ 0) small)|].
  cbn. repeat split; lia.
Qed.

Theorem wf : VEnvWF E.
Proof.
  exact (VEnvWF_add_defeq (VEnvWF_add_defeq with_const_wf (rule_wf (le_n 1)))
    (VDefEqWF_mono (venv_add_defeq_ordered with_const (rule 1)) (rule_wf (Nat.le_0_l 1)))).
Qed.

(** The two computations can be used at every well-scoped instance. *)
Lemma compute_projection W v i : vlevel_wf W v -> i <= 1 ->
  VIsDefEq E W [] (VApp (VConst c [v]) (projection v i))
    (projection (VLSucc v) i) (projection_type (VLSucc v)).
Proof.
  intros lv small.
  assert (mem : venv_defeqs E (rule i)).
  { apply rules. destruct i as [|[|k]]; [now left|now right|lia]. }
  exact (@VDF_extra E W [] (rule i) [v] mem (Forall_cons v lv (Forall_nil _)) eq_refl).
Qed.

Theorem promote_equal W v :
  vlevel_wf W v -> projections_equal E W v -> projections_equal E W (VLSucc v).
Proof.
  intros lv eq.
  pose proof (@promote_typed E W v eq_refl lv) as f.
  exact (VDF_trans (VDF_symm (compute_projection lv (le_n 1)))
    (VDF_trans (VDF_appDF f eq) (compute_projection lv (Nat.le_0_l 1)))).
Qed.

Theorem all_projections n : projections_equal E 0 (strat_numeral n).
Proof.
  induction n as [|n ih].
  - pose proof (strat_numeral_wf 0) as w.
    exact (proj2 (projections_iff wf w) (proj1 (projections_untyped_iff wf w) (at_zero wf))).
  - exact (promote_equal (strat_numeral_wf n) ih).
Qed.

Theorem all_numbers n : at_number E n.
Proof. exists (projection_type (strat_numeral n)). exact (all_projections n). Qed.

(** This example escapes the earlier relative completeness theorem.
    Its new rules have applications as left sides, hence neither is a
    literal selector rule. The unbounded numerical spectrum alone
    excludes the finite alternative of family_spectrum. *)
Lemma no_literal W v : ~ venv_defeqs E (selector_at W v).
Proof. rewrite rules. intros [h|h]; discriminate h. Qed.

Theorem outside_family : ~ SparseFamily.family E.
Proof.
  intro fam. destruct (family_spectrum wf fam) as [[[W [v [mem _]]] _]|[n [_ [_ [bound _]]]]].
  - exact (no_literal mem).
  - exact (Nat.nle_succ_diag_l n (proj1 (bound (S n)) (all_numbers (S n)))).
Qed.

Print Assumptions introduce.
Print Assumptions lookup.
Print Assumptions rules.
Print Assumptions inventory.
Print Assumptions selector_typed.
Print Assumptions signature_wf.
Print Assumptions with_const_wf.
Print Assumptions promote_typed.
Print Assumptions rule_wf.
Print Assumptions wf.
Print Assumptions compute_projection.
Print Assumptions promote_equal.
Print Assumptions all_projections.
Print Assumptions all_numbers.
Print Assumptions no_literal.
Print Assumptions outside_family.
