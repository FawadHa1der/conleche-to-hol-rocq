(** Constant-free judgments ordered by inclusion. This comparison
    concerns the stated representatives, including the numerical limit. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Injectivity PureMoreTransport StratClosed StratPositive
  Elimination GenericRank ErasedRank Spectrum Unbounded WeakHead Interpret
  Conservative Universal SparseSpectrum PropSelectors Singleton SingletonCases
  SingletonBridge IndexedErase PromotionErase.
From Joint Require HiddenDecl HiddenPure Promote NumericLimit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive degree :=
| Bare
| Propositions
| Finite (n:nat)   (* S(n+1) *)
| Numerical
| Total.

Definition below a b :=
  match a,b with
  | Bare,_ | _,Total => True
  | _,Bare | Total,_ => False
  | Propositions,_ | _,Numerical => True
  | Finite n,Finite k => n <= k
  | _,_ => False
  end.

Inductive represents : degree -> VEnv -> Prop :=
| empty_case : represents Bare venv_empty
| single_case s U v E :
    vlevel_wf U v -> venv_add_induct venv_empty (block_at s U v) = Some E ->
    safe s U v = true -> represents Bare E
| hidden_case U v E :
    vlevel_wf U v -> venv_add_induct venv_empty (HiddenDecl.decl U v) = Some E ->
    safe_target U v = false -> represents Propositions E
| finite_case n E :
    venv_add_induct venv_empty (Elim.decl 0 (strat_numeral (S n))) = Some E ->
    represents (Finite n) E
| numerical_case : represents Numerical Promote.E
| total_case E :
    venv_add_induct venv_empty (Elim.decl 1 (VLParam 0)) = Some E ->
    represents Total E.

Lemma ranked_wf d E : represents d E -> VEnvWF E.
Proof.
  destruct 1.
  - exact VEnvWF_empty.
  - exact (case_wf H H0).
  - exact (VEnvDeclsWF_to_VEnvWF (HiddenDecl.step H H0)).
  - exact (VEnvDeclsWF_to_VEnvWF (Elim.step (strat_numeral_wf (S n)) H)).
  - exact Promote.wf.
  - exact (VEnvDeclsWF_to_VEnvWF (@Elim.step 1 (VLParam 0) E (Nat.lt_0_succ 0) H)).
Qed.

Lemma numeral_ceiling n : ceiling (strat_numeral n) = Some n.
Proof. apply ceiling_some, vlevel_equiv_refl. Qed.

Lemma initial_no_props E : VEnvWF E -> DefEqInjectivity E -> ~ selectors E.
Proof. intros wf inj sel. exact (injection_excludes wf inj (selectors_program wf sel)). Qed.

Lemma fixed_rank d E : represents d E ->
  (selectors E <-> below Propositions d) /\
  (forall n, at_number E (S n) <-> below (Finite n) d) /\
  (collapsed E <-> below Total d).
Proof.
  intro rep. pose proof (ranked_wf rep) as wf.
  assert (initial : DefEqInjectivity E ->
      ~ selectors E /\ (forall n, ~ at_number E (S n)) /\ ~ collapsed E).
  { intro i. pose proof (initial_no_props wf i) as no.
    assert (one : ~ at_number E 1) by (intro h; exact (no (first_rank_selects wf h))).
    split; [exact no|]. split; [|exact (no_first_collapse wf one)].
    intros n h. exact (one (@downward E (S n) 1 wf ltac:(lia) h)). }
  destruct rep as [|s U v E w add ok|U v E w add bad|k E add| |E add]; cbn [below].
  - destruct (initial empty_injectivity) as [p [num top]]. intuition eauto.
  - destruct (initial (proj2 (case_injection w add) ok)) as [p [num top]]. intuition eauto.
  - pose proof (@case_selectors Hidden U v E w add bad) as p.
    pose proof (@case_no_one Hidden U v E w add) as one.
    split; [tauto|]. split.
    + intros n. split; [intro h; exact (one (@downward E (S n) 1 wf ltac:(lia) h))|tauto].
    + exact (conj (no_first_collapse wf one) (fun f => False_rect _ f)).
  - pose proof (strat_numeral_wf (S k)) as w.
    pose proof (finite_exact w add (numeral_ceiling (S k))) as spec.
    pose proof (first_rank_selects wf (proj2 (spec 1) ltac:(lia))) as p.
    split; [tauto|]. split.
    + intro n. rewrite spec. lia.
    + rewrite (collapse_ceiling w add), numeral_ceiling. intuition discriminate.
  - pose proof (first_rank_selects wf (Promote.all_numbers 1)) as p.
    split; [tauto|]. split.
    + intro n. split; [tauto|intro;exact (Promote.all_numbers (S n))].
    + exact (conj NumericLimit.incomplete (fun f => False_rect _ f)).
  - pose proof (proj2 (@collapse_ceiling E 1 (VLParam 0) (Nat.lt_0_succ 0) add) eq_refl) as c.
    assert (all : forall n, at_number E n).
    { intro n. apply (proj2 (projections_untyped_iff wf (strat_numeral_wf n))).
      apply (proj1 (erased_rank_iff wf (strat_numeral_wf n))).
      exact (proj1 (collapse_iff_erasure wf) c 0 _ (strat_numeral_wf n)). }
    pose proof (first_rank_selects wf (all 1)). intuition auto.
Qed.

Lemma pure_numbers E F n :
  VEnvWF E -> PureInclusion E F -> at_number E n -> at_number F n.
Proof.
  intros wf sub h. exists (projection_type (strat_numeral n)).
  refine (sub 0 [] _ _ _ (Forall_nil _) _ _ _
    (proj2 (projections_iff wf (strat_numeral_wf n))
      (proj1 (projections_untyped_iff wf (strat_numeral_wf n)) h))); cbn; tauto.
Qed.

Lemma limit_inclusion d F : represents d F ->
  (PureInclusion Promote.E F <-> below Numerical d).
Proof.
  intro rep. pose proof (ranked_wf rep) as wf.
  destruct (fixed_rank rep) as [_ [num top]].
  split.
  - intro sub.
    assert (all : forall n, below (Finite n) d)
      by (intro n; exact (proj1 (num n) (pure_numbers Promote.wf sub (Promote.all_numbers _)))).
    destruct d; cbn [below] in *; [exact (all 0)|exact (all 0)| |exact I|exact I].
    specialize (all (S n)). lia.
  - intro le. destruct rep; try contradiction.
    + intros W G x y T _ _ _ _ eq. exact eq.
    + exact (promote_in_full wf (proj2 top I)).
Qed.

Lemma empty_inclusion F : VEnvWF F -> PureInclusion venv_empty F.
Proof.
  intro wf. assert (sub : IncludedTheory venv_empty F).
  { apply theory_inclusion; [exact wf|intros n ci e;discriminate|intros d e;contradiction]. }
  intros W G x y T _ _ _ _. apply sub.
Qed.

Lemma single_inclusion s U v E F :
  vlevel_wf U v -> venv_add_induct venv_empty (block_at s U v) = Some E ->
  safe s U v = true -> VEnvWF F -> PureInclusion E F.
Proof.
  intros w add good wf. destruct s.
  - apply (proj2 (HiddenPure.pure_test w add wf)). change (safe_target U v = true) in good. rewrite good. discriminate.
  - intros W G x y T g a b c j. exact (@empty_inclusion F wf W G _ _ _ g a b c
      (@indexed_pure _ U v E w add W G _ _ _ g a b c j)).
  - intros W G x y T g a b c j. exact (@empty_inclusion F wf W G _ _ _ g a b c
      (@indexed_pure _ U v E w add W G _ _ _ g a b c j)).
Qed.

Theorem mixed_order a b E F : represents a E -> represents b F ->
  (PureInclusion E F <-> below a b).
Proof.
  intros left right. pose proof (ranked_wf right) as wf.
  destruct (fixed_rank right) as [prop [num top]].
  destruct left as [|s U v E w add ok|U v E w add bad|k E add| |E add].
  - split; [intro; destruct b;exact I|intro;exact (empty_inclusion wf)].
  - split; [intro; destruct b;exact I|intro;exact (single_inclusion w add ok wf)].
  - rewrite (HiddenPure.pure_test w add wf), bad. tauto.
  - rewrite (pure_test (strat_numeral_wf (S k)) add wf). exact (num k).
  - exact (limit_inclusion right).
  - rewrite (@pure_test E F 1 (VLParam 0) (Nat.lt_0_succ 0) add wf),
      (@selector_spectrum F 1 (VLParam 0) wf (Nat.lt_0_succ 0)). exact top.
Qed.

(** Everything except Numerical comes with an actual VEnvDeclsWF
    witness. The promotion example is certified only as VEnvWF. *)
Theorem realized a :
  exists E, represents a E /\ (a <> Numerical -> VEnvTraceWF E).
Proof.
  destruct a.
  - exists venv_empty. split; [constructor|intro;exists [];constructor].
  - destruct (exists_addInduct (@HiddenDecl.declaration_wf 0 (VLSucc VLZero) I)) as [E add].
    exists E. split; [exact (@hidden_case 0 (VLSucc VLZero) E I add eq_refl)|].
    intro. eexists. exact (@HiddenDecl.step 0 (VLSucc VLZero) E I add).
  - pose proof (strat_numeral_wf (S n)) as w.
    destruct (exists_addInduct (Elim.declaration_wf w)) as [E add].
    exists E. split; [exact (@finite_case n E add)|intro;eexists;exact (Elim.step w add)].
  - exists Promote.E. split; [constructor|contradiction].
  - destruct (exists_addInduct (@Elim.declaration_wf 1 (VLParam 0) (Nat.lt_0_succ 0))) as [E add].
    exists E. split; [exact (total_case add)|].
    intro. eexists. exact (@Elim.step 1 (VLParam 0) E (Nat.lt_0_succ 0) add).
Qed.

Print Assumptions ranked_wf.
Print Assumptions numeral_ceiling.
Print Assumptions initial_no_props.
Print Assumptions fixed_rank.
Print Assumptions pure_numbers.
Print Assumptions limit_inclusion.
Print Assumptions empty_inclusion.
Print Assumptions single_inclusion.
Print Assumptions mixed_order.
Print Assumptions realized.
