(** Eliminate all four signatures simultaneously. The recursor itself
    can be interpreted in every environment. The selector equation is
    needed only to account for the two computation rules. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ProofBranches Elimination ErasedRank GenericRank
  Spectrum WeakHead StratChain StratGeneric PureMoreTransport
  SelectorTheory Interpret CollapseTest Unbounded.
Import ListNotations Branches Elim.
Set Implicit Arguments.
Unset Strict Implicit.

Module Closed.
Definition top := VForallE strat_bottom strat_bottom.
Definition point := VLam strat_bottom (VBVar 0).
Definition motive v := VForallE top (VSort v).
Definition fibre i := VApp (VBVar i) point.
Definition first v :=
  VLam (motive v) (VLam (fibre 0) (VLam (fibre 1) (VLam top (VBVar 2)))).
Definition first_type v := VForallE (motive v) (VForallE (fibre 0) (VForallE (fibre 1)
  (VForallE top (VApp (VBVar 3) (VBVar 0))))).
Definition images v c :=
  if name_eqb c nameF then first v else if name_eqb c nameB then top else point.

Lemma images_closed v c : vclosed (images v c).
Proof.
  unfold images. destruct (name_eqb c nameF), (name_eqb c nameB);
    cbn; repeat split; lia.
Qed.

Lemma top_wf F U G : VHasType F U G top (VSort VLZero).
Proof.
  exact (@strat_prop_product F U G _ _ _ VLZero I (strat_bottom_typed F U G)
    (strat_bottom_typed F U _)).
Qed.

Lemma point_wf F U G : VHasType F U G point top.
Proof.
  exact (VHasType_lam (strat_bottom_typed F U G)
    (@VHasType_bvar F U _ _ _ (VLookupZero strat_bottom G))).
Qed.

Lemma first_wf F U v :
  vlevel_wf U v -> VHasType F U [] (first v) (first_type v).
Proof.
  intro w. pose proof (VHasType_forallE (top_wf F U [])
    (VHasType_sort F U [top] v w)) as dom.
  assert (a : VHasType F U [motive v] (fibre 0) (VSort v)).
  { refine (@VHasType_app F U _ (VBVar 0) point top (VSort v) _ (point_wf F U _)).
    apply VDF_bvar; vlk. }
  assert (b : VHasType F U [fibre 0;motive v] (fibre 1) (VSort v)).
  { refine (@VHasType_app F U _ (VBVar 1) point top (VSort v) _ (point_wf F U _)).
    apply VDF_bvar; vlk. }
  set (D := [top;fibre 1;fibre 0;motive v]).
  assert (conv : VIsDefEq F U D (fibre 3) (VApp (VBVar 3) (VBVar 0)) (VSort v)).
  { refine (@VDF_appDF F U D (VBVar 3) (VBVar 3) point (VBVar 0) top (VSort v) _
      (VDF_proofIrrel (top_wf F U D) (point_wf F U D) _)); apply VDF_bvar; vlk. }
  assert (x : VHasType F U D (VBVar 2) (fibre 3)) by (apply VDF_bvar; vlk).
  exact (VHasType_lam dom (VHasType_lam a (VHasType_lam b
    (VHasType_lam (top_wf F U _) (VDF_defeqDF conv x))))).
Qed.
End Closed.

Theorem realizes_closed E F U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  realizes E F (Closed.images v).
Proof.
  intros w add c ci h. cbn in add. inversion add; subst E.
  change ((if name_eqb c nameF then Some (constant U v)
    else if name_eqb c nameR then Some cSig
    else if name_eqb c nameL then Some cSig
    else if name_eqb c nameB then Some bSig else None) = Some ci) in h.
  destruct (name_eqb c nameF) eqn:f.
  - inversion h; subst ci. apply name_eqb_eq in f. subst c. exact (Closed.first_wf F w).
  - destruct (name_eqb c nameR) eqn:r.
    + inversion h; subst ci. apply name_eqb_eq in r. subst c. exact (Closed.point_wf F 0 []).
    + destruct (name_eqb c nameL) eqn:l.
      * inversion h; subst ci. apply name_eqb_eq in l. subst c. exact (Closed.point_wf F 0 []).
      * destruct (name_eqb c nameB) eqn:b; [|discriminate].
        inversion h; subst ci. apply name_eqb_eq in b. subst c. exact (Closed.top_wf F 0 []).
Qed.

Definition PureInclusion (E F:VEnv) :=
  forall W G x y T, Forall constant_free G ->
  constant_free x -> constant_free y -> constant_free T ->
  VIsDefEq E W G x y T -> VIsDefEq F W G x y T.

Theorem pure_test E F U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvWF F -> (PureInclusion E F <-> equal_selectors F U v).
Proof.
  intros w add wf. split.
  - intro sub. exists (projection_type v).
    refine (sub U [] _ _ _ (Forall_nil _) _ _ _
      (proj2 (projections_iff (VEnvDeclsWF_to_VEnvWF (step w add)) w)
        (recursor_erases w add))); cbn; tauto.
  - intros s W G x y T hg hx hy ht h.
    pose proof (@interpret_elim E F U v (Closed.images v) w add wf s
      (Closed.images_closed v) (realizes_closed F w add) W G x y T h) as out.
    rewrite (interpret_ctx_free _ hg), (interpret_free _ hx), (interpret_free _ hy),
      (interpret_free _ ht) in out. exact out.
Qed.

Definition minimal U v := venv_add_defeq venv_empty (selector_at U v).

Lemma minimal_wf U v : vlevel_wf U v -> VEnvWF (minimal U v).
Proof. intro w. exact (VEnvWF_add_defeq VEnvWF_empty (selector_at_wf _ w)). Qed.

Lemma minimal_selectors U v : vlevel_wf U v -> equal_selectors (minimal U v) U v.
Proof.
  intro w. exists (projection_type v).
  exact (@VIsDefEq_extra0 _ (selector_at U v) (minimal_wf w) (or_introl eq_refl)).
Qed.

Theorem conservative E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  PureInclusion E (minimal U v) /\ IncludedTheory (minimal U v) E.
Proof.
  intros w add. pose proof (VEnvDeclsWF_to_VEnvWF (step w add)) as wf.
  split; [exact (proj2 (pure_test w add (minimal_wf w)) (minimal_selectors w))|].
  apply theory_inclusion; [exact wf|intros n ci impossible; discriminate|].
  intros df [->|[]]. exact (proj2 (projections_iff wf w) (recursor_erases w add)).
Qed.

Theorem same_collapse E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  (collapsed E <-> collapsed (minimal U v)).
Proof.
  intros w add. pose proof (VEnvDeclsWF_to_VEnvWF (step w add)) as wf.
  destruct (conservative w add) as [toD toE].
  rewrite <- (sort_test wf), <- (sort_test (minimal_wf w)). split.
  - exact (toD 1 [] (VSort (VLParam 0)) (VSort (VLParam 0)) (VSort VLZero) (Forall_nil _) I I I).
  - apply toE.
Qed.

Theorem same_spectrum E U v W u :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  vlevel_wf W u ->
  (equal_selectors E W u <-> equal_selectors (minimal U v) W u).
Proof.
  intros w add wu. pose proof (VEnvDeclsWF_to_VEnvWF (step w add)) as wf.
  destruct (conservative w add) as [toD toE].
  split.
  - intro s. exists (projection_type u).
    refine (toD W [] _ _ _ (Forall_nil _) _ _ _
      (proj2 (projections_iff wf wu) (proj1 (projections_untyped_iff wf wu) s)));
      cbn; tauto.
  - intros [T eq]. exists T. apply toE. exact eq.
Qed.

Print Assumptions Closed.images_closed.
Print Assumptions Closed.top_wf.
Print Assumptions Closed.point_wf.
Print Assumptions Closed.first_wf.
Print Assumptions realizes_closed.
Print Assumptions pure_test.
Print Assumptions minimal_wf.
Print Assumptions minimal_selectors.
Print Assumptions conservative.
Print Assumptions same_collapse.
Print Assumptions same_spectrum.
