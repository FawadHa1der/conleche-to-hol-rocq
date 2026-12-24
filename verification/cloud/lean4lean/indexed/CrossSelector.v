(** Eliminate the three matching lambda binders. Comparing the distinct bound variables tests proof irrelevance exactly at their binder level. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive SemanticModel
  UniverseSoundness DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader DualChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import CrossBase.
Lemma infer_only_step n env ps g x :
  infer_type_method (checker (S n) env ps) g x = infer_step (checker n env ps) n env ps false g x.
Proof. reflexivity. Qed.
Lemma core_step n env ps g x :
  whnf_core_method (inference_only (checker (S n) env ps)) true g x =
    whnf_core_step (checker n env ps) n env ps true g x.
Proof. reflexivity. Qed.
Lemma lazy_vars m rec n env ps g i j : Nat.eqb i j = false ->
  core_lazy_delta (S m) rec n env ps g (EBVar i) (EBVar j) =
  Accept (ConversionStuck (EBVar i) (EBVar j)).
Proof.
  intro h. cbn [core_lazy_delta]. unfold core_quick,core_alpha_eq; cbn [core_alpha fst]. rewrite h. unfold core_offset. destruct (core_nat_ready env); reflexivity.
Qed.
Lemma finish_vars rec n env ps g i j :
  core_finish_conversion rec n env ps g (EBVar i) (EBVar j) =
  compare_after_whnf rec n env g (EBVar i) (EBVar j).
Proof. reflexivity. Qed.
Lemma ne_vars n env ps g v (b:bool) :
  check_level ps v = Accept tt ->
  let ge := push_binding (push_binding (push_binding g (ESort v) None) (EBVar 0) None) (EBVar 1) None in
  defeq_method (checker (S (S n)) env ps) ge (EBVar (arm b)) (EBVar (arm (negb b))) =
    level_equiv (S n) v LZero.
Proof.
  intro h. cbv zeta. destruct b; rewrite head_step_eq;
    unfold defeq_step; cbn [core_quick arm negb core_alpha_eq core_alpha fst Nat.eqb Syntax.bind
      core_true_shortcut core_is_true andb].
  all: unfold core_proof_irrel, sort_of; cbn [inference_only infer_method whnf_method defeq_method].
  all: rewrite !infer_only_step; cbv [infer_step bound_context push_binding nth_error
    binding_type lift Nat.leb Nat.add]; cbn [Syntax.bind].
  all: rewrite infer_only_step; cbv [infer_step bound_context nth_error binding_type lift Nat.leb Nat.add]; cbn [Syntax.bind].
  all: rewrite whnf_sort by exact h; cbn [Syntax.bind].
  all: destruct (level_equiv (S n) v LZero) as [[|]|err|reason] eqn:decision; try reflexivity.
  all: cbn [Syntax.bind]; rewrite !core_step;
    cbn [whnf_core_step bound_context nth_error binding_value Syntax.bind];
    rewrite lazy_vars by reflexivity; cbn [Syntax.bind]; rewrite finish_vars;
    unfold compare_after_whnf; cbn [core_alpha_eq core_alpha fst Nat.eqb].
  all: unfold sort_of; cbn [inference_only infer_method whnf_method defeq_method].
  all: do 2 (rewrite infer_only_step; cbv [infer_step bound_context nth_error binding_type lift Nat.leb Nat.add]; cbn [Syntax.bind]).
  all: rewrite whnf_sort by exact h; cbn [Syntax.bind]; rewrite decision; reflexivity.
Qed.
Lemma lam_compare n env ps g A a b r :
  core_alpha_eq (ELam NameAnon BDefault A a) (ELam NameAnon BDefault A b) = false ->
  core_alpha_eq A A = true ->
  defeq_method (checker (S n) env ps) (push_binding g A None) a b = r ->
  defeq_method (checker (S (S n)) env ps) g
    (ELam NameAnon BDefault A a) (ELam NameAnon BDefault A b) = r.
Proof.
  intros no good step. rewrite head_step_eq.
  unfold defeq_step, core_quick. rewrite no.
  cbn [inference_only defeq_method].
  rewrite (defeq_alpha _ _ _ _ good). cbn [Syntax.bind]. rewrite step.
  destruct r; reflexivity.
Qed.
Lemma sel_compare n env ps g v b :
  check_level ps v = Accept tt -> level_eqb v v = true ->
  defeq_method (checker (5+n) env ps) g
    (selector v (arm b)) (selector v (arm (negb b))) = level_equiv (S n) v LZero.
Proof.
  intros h e. unfold selector. cbn [Nat.add].
  do 3 (apply lam_compare; [destruct b; lazy -[level_eqb]; try rewrite e; reflexivity
    |lazy -[level_eqb]; try rewrite e; reflexivity|]).
  exact (ne_vars n env g b h).
Qed.

Print Assumptions infer_only_step.
Print Assumptions core_step.
Print Assumptions lazy_vars.
Print Assumptions finish_vars.
Print Assumptions ne_vars.
Print Assumptions lam_compare.
Print Assumptions sel_compare.
