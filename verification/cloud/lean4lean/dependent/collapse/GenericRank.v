(** One equation decides erasure of an entire universe.
    In X : Sort v, x : X, y : X, ask only whether x equals y.
    This generic judgment specializes to every context and every
    universe instance. No injectivity assumption is used in either
    direction until the characterization by level zero. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StrengthClosed ProofBranches Elimination
  EliminationExact ErasedRank StratPositive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition generic_context v := [VBVar 1; VBVar 0; VSort v].
Definition generic_rank E U v :=
  VIsDefEq E U (generic_context v) (VBVar 1) (VBVar 0) (VBVar 2).

Lemma generic_wf E U v :
  vlevel_wf U v -> VCtxWF E U (generic_context v).
Proof.
  intro wv. split.
  - split.
    + split; [exact I|]. exists (VLSucc v). exact (VHasType_sort E U [] v wv).
    + exists v. apply VDF_bvar. exact (VLookupZero (VSort v) []).
  - exists v. apply VDF_bvar.
    exact (VLookupSucc (VBVar 0) (VLookupZero (VSort v) [])).
Qed.

(** Even an equality with a hidden result type suffices. Conversion
    peeling at a variable uses its unique lookup, without cancellation
    at either products or sorts. *)
Lemma variable_path {E U G i A T} :
  VEnvWF E -> VCtxWF E U G -> VLookup G i A ->
  VHasType E U G (VBVar i) T -> cast_path E U G A T.
Proof.
  intros wf wg look t.
  destruct (peel_cast wf wg
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg t))))
    as [B [core path]].
  assert (A = B).
  { inversion core; subst. eapply VLookup_deterministic; eassumption. }
  now subst B.
Qed.

Lemma variable_retype {E U G i y A} :
  VEnvWF E -> VCtxWF E U G -> VLookup G i A ->
  VIsDefEqU E U G (VBVar i) y -> VIsDefEq E U G (VBVar i) y A.
Proof.
  intros wf wg look [T eq].
  exact (cast_apply (cast_reverse (variable_path wf wg look (VIsDefEq_refl_l eq))) eq).
Qed.

Lemma generic_typed_iff {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (VIsDefEqU E U (generic_context v) (VBVar 1) (VBVar 0) <-> generic_rank E U v).
Proof.
  intros wf wv. split.
  - exact (variable_retype wf (@generic_wf E U v wv)
      (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) [VSort v]))).
  - intro h. now exists (VBVar 2).
Qed.

Lemma erased_generic {E U v} :
  vlevel_wf U v -> erased_rank E U v -> generic_rank E U v.
Proof.
  intros wv erase. unfold generic_rank. apply (erase _ _ _ _ (@generic_wf E U v wv)).
  - exact (VDF_bvar (VLookupSucc (VBVar 1)
      (VLookupSucc (VBVar 0) (VLookupZero (VSort v) [])))).
  - exact (VDF_bvar (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) [VSort v]))).
  - exact (VDF_bvar (VLookupZero (VBVar 1) [VBVar 0; VSort v])).
Qed.

Lemma generic_erased {E U v} :
  VEnvWF E -> vlevel_wf U v -> generic_rank E U v -> erased_rank E U v.
Proof.
  intros wf wv test G T x y wg ty a b.
  pose proof (VCtxSubstEq_cons_explicit (VCtxSubstEq_nil E U G vsubst_id vsubst_id)
    (VHasType_sort E U [] v wv) ty) as q.
  pose proof (VCtxSubstEq_cons_explicit q
    (@VHasType_bvar E U [VSort v] 0 _ (VLookupZero (VSort v) [])) a) as qx.
  pose proof (VCtxSubstEq_cons_explicit qx
    (@VHasType_bvar E U [VBVar 0; VSort v] 1 _
      (VLookupSucc (VBVar 0) (VLookupZero (VSort v) []))) b) as qxy.
  exact (VIsDefEq_substDF wf wg qxy test).
Qed.

Lemma generic_instances {E U v} :
  VEnvWF E -> generic_rank E U v -> erased_instances E U v.
Proof.
  intros wf h W us _ ok.
  exact (generic_erased wf (vlevel_inst_wf_any v ok) (VIsDefEq_instL ok h)).
Qed.

Lemma instances_erased {E U v} :
  vlevel_wf U v -> erased_instances E U v -> erased_rank E U v.
Proof.
  intros wv irr. specialize (irr U _ (vlevel_params_length U) (vlevel_params_wf U)).
  now rewrite (@vlevel_inst_params U v wv) in irr.
Qed.

Theorem generic_rank_iff {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (generic_rank E U v <-> erased_rank E U v).
Proof. intros wf wv. split; [exact (generic_erased wf wv)|exact (erased_generic wv)]. Qed.

Theorem erased_rank_iff {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (erased_rank E U v <-> erased_instances E U v).
Proof.
  intros wf wv. split; [|exact (instances_erased wv)].
  intro h. exact (generic_instances wf (erased_generic wv h)).
Qed.

Theorem generic_instances_iff {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (VIsDefEqU E U (generic_context v) (VBVar 1) (VBVar 0) <-> erased_instances E U v).
Proof.
  intros wf wv.
  rewrite (generic_typed_iff wf wv), (generic_rank_iff wf wv), (erased_rank_iff wf wv).
  reflexivity.
Qed.

Theorem erased_rank_exact {E U v} :
  VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (erased_rank E U v <-> vlevel_equiv v VLZero).
Proof.
  intros wf inj wv. rewrite (erased_rank_iff wf wv). exact (@erased_exact E U v wf inj wv).
Qed.

Theorem generic_rank_exact {E U v} :
  VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (VIsDefEqU E U (generic_context v) (VBVar 1) (VBVar 0) <-> vlevel_equiv v VLZero).
Proof.
  intros wf inj wv. rewrite (generic_instances_iff wf wv). exact (@erased_exact E U v wf inj wv).
Qed.

Print Assumptions generic_wf.
Print Assumptions variable_retype.
Print Assumptions generic_typed_iff.
Print Assumptions generic_rank_iff.
Print Assumptions erased_rank_iff.
Print Assumptions generic_instances_iff.
Print Assumptions erased_rank_exact.
Print Assumptions generic_rank_exact.

(** The comparison of genuinely dependent branches is equivalent to
    the test at one arbitrary type. It only requires the two proof
    constants. A recursor and its equations are unnecessary here. *)
Section DependentBranches.
Import ProofBranches.Branches Elimination.Elim.

Lemma dependent_wf {E U v} :
  Base E -> vlevel_wf U v -> VCtxWF E U (ctx v).
Proof.
  intros h wv.
  exact (vctx_cons (vctx_cons (vctx_cons (I : VCtxWF E U []) (tm h wv []))
    (tleft h)) (tright h)).
Qed.

Lemma family_agrees {E U v} :
  Base E -> VIsDefEq E U (ctx v) (family 2 L) (family 2 R) (VSort v).
Proof.
  intro h.
  assert (m : VHasType E U (ctx v) (VBVar 2) (motive v)).
  { apply VDF_bvar; unfold ctx; vlk. }
  exact (VDF_appDF m (VDF_proofIrrel (tb h _) (tl h _) (tr h _))).
Qed.

Theorem dependent_iff {E U v} :
  Base E -> VEnvWF E -> vlevel_wf U v ->
  (VIsDefEqU E U (ctx v) (VBVar 1) (VBVar 0) <-> erased_instances E U v).
Proof.
  intros h wf wv. pose proof (dependent_wf h wv) as wg.
  rewrite <- (erased_rank_iff wf wv).
  split.
  - intro same. refine (all_branches h wf wv _).
    eapply variable_retype; [exact wf|exact wg| |exact same].
    unfold ctx; vlk.
  - intro irr. exists (family 2 L).
    pose proof (@family_agrees E U v h) as eq.
    exact (irr _ _ _ _ wg (VIsDefEq_refl_l eq)
      (@fst_typed E U v) (VDF_defeqDF (VDF_symm eq) (@snd_typed E U v))).
Qed.

Corollary branches_iff_generic {E U v} :
  Base E -> VEnvWF E -> vlevel_wf U v ->
  (VIsDefEqU E U (ctx v) (VBVar 1) (VBVar 0) <->
   VIsDefEqU E U (generic_context v) (VBVar 1) (VBVar 0)).
Proof.
  intros h wf wv.
  rewrite (dependent_iff h wf wv), (generic_instances_iff wf wv). reflexivity.
Qed.
End DependentBranches.

(** One closed equation between projections. Opening a lambda at its
    prescribed product type does not require product cancellation. *)
Definition projection v i :=
  VLam (VSort v) (VLam (VBVar 0) (VLam (VBVar 1) (VBVar i))).
Definition projection_type v :=
  VForallE (VSort v) (VForallE (VBVar 0) (VForallE (VBVar 1) (VBVar 2))).
Definition projections_equal E U v :=
  VIsDefEq E U [] (projection v 1) (projection v 0) (projection_type v).

Theorem projections_iff {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (projections_equal E U v <-> erased_instances E U v).
Proof.
  intros wf wv. rewrite <- (erased_rank_iff wf wv), <- (generic_rank_iff wf wv).
  pose proof (VHasType_sort E U [] v wv) as ty.
  pose proof (@VHasType_bvar E U [VSort v] 0 _ (VLookupZero (VSort v) [])) as a.
  pose proof (@VHasType_bvar E U [VBVar 0; VSort v] 1 _
    (VLookupSucc (VBVar 0) (VLookupZero (VSort v) []))) as b.
  pose proof (@VHasType_bvar E U (generic_context v) 1 _
    (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) [VSort v]))) as x.
  pose proof (@VHasType_bvar E U (generic_context v) 0 _
    (VLookupZero (VBVar 1) [VBVar 0; VSort v])) as y.
  split.
  - intro h. pose proof (VEnvWF_closed wf) as cl.
    pose proof (VHasType_lam b x) as l. pose proof (VHasType_lam b y) as r.
    exact (apply_at_fresh cl
      (apply_at_fresh cl (apply_at_fresh cl h (VHasType_lam a l) (VHasType_lam a r))
        l r) x y).
  - intro h. exact (VDF_lamDF ty (VDF_lamDF a (VDF_lamDF b h))).
Qed.

Theorem projections_exact {E U v} :
  VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (projections_equal E U v <-> vlevel_equiv v VLZero).
Proof.
  intros wf inj wv. rewrite (projections_iff wf wv). exact (@erased_exact E U v wf inj wv).
Qed.

Print Assumptions dependent_iff.
Print Assumptions branches_iff_generic.
Print Assumptions projections_iff.
Print Assumptions projections_exact.

(** Two variable projections always have exactly the same possible
    result types when their lookups agree. This extends through each
    common binder, even if product cancellation is false. *)
Definition shares_types E U G x y :=
  forall A, VHasType E U G x A -> VHasType E U G y A.

Lemma shares_variable {E U G i A y} :
  VEnvWF E -> VCtxWF E U G -> VLookup G i A -> VHasType E U G y A ->
  shares_types E U G (VBVar i) y.
Proof.
  intros wf wg look ty T tx.
  exact (cast_apply (variable_path wf wg look tx) ty).
Qed.

Lemma shares_lambda {E U G A x y} :
  VEnvWF E -> VCtxWF E U G -> shares_types E U (A :: G) x y ->
  shares_types E U G (VLam A x) (VLam A y).
Proof.
  intros wf wg shared T hx.
  destruct (lambda_path wf wg hx) as [B [[u ha] [tx path]]].
  exact (cast_apply path (VHasType_lam ha (shared B tx))).
Qed.

Lemma shares_reflect {E U G A x y} :
  VEnvWF E -> VCtxWF E U G -> shares_types E U (A :: G) x y ->
  VIsDefEqU E U G (VLam A x) (VLam A y) -> VIsDefEqU E U (A :: G) x y.
Proof.
  intros wf wg shared [T eq].
  destruct (lambda_path wf wg (VIsDefEq_refl_l eq)) as [B [_ [tx path]]].
  exists B. exact (apply_at_fresh (VEnvWF_closed wf)
    (cast_apply (cast_reverse path) eq) tx (shared B tx)).
Qed.

Theorem shares_enclose E U D G x y :
  VEnvWF E -> VCtxWF E U (G ++ D) -> shares_types E U (G ++ D) x y ->
  (VIsDefEqU E U D (enclose G x) (enclose G y) <-> VIsDefEqU E U (G ++ D) x y).
Proof.
  intros wf. revert x y. induction G as [|A G ih]; intros x y wg shared.
  - reflexivity.
  - split.
    + intro eq. exact (shares_reflect wf (proj1 wg) shared
        (proj1 (ih _ _ (proj1 wg) (shares_lambda wf (proj1 wg) shared)) eq)).
    + exact (@enclose_preserve E U D (A :: G) x y wg).
Qed.

Theorem projections_untyped_iff {E U v} :
  VEnvWF E -> vlevel_wf U v ->
  (VIsDefEqU E U [] (projection v 1) (projection v 0) <-> erased_instances E U v).
Proof.
  intros wf wv. rewrite <- (generic_instances_iff wf wv).
  apply (@shares_enclose E U [] (generic_context v) (VBVar 1) (VBVar 0)
    wf (@generic_wf E U v wv)).
  exact (shares_variable wf (@generic_wf E U v wv)
    (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) [VSort v]))
    (VDF_bvar (VLookupZero (VBVar 1) [VBVar 0; VSort v]))).
Qed.

Theorem projections_untyped_exact {E U v} :
  VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (VIsDefEqU E U [] (projection v 1) (projection v 0) <-> vlevel_equiv v VLZero).
Proof.
  intros wf inj wv. rewrite (projections_untyped_iff wf wv). exact (@erased_exact E U v wf inj wv).
Qed.

Print Assumptions shares_enclose.
Print Assumptions projections_untyped_iff.
Print Assumptions projections_untyped_exact.

(** A closed projection exposes the level expression syntactically, so
    the final test checks scope too. Neither endpoint, context nor type
    has to be provided by the caller beyond the level itself. *)
Theorem projections_raw {E U v} :
  VEnvWF E ->
  (VIsDefEqU E U [] (projection v 1) (projection v 0) <->
    vlevel_wf U v /\ erased_instances E U v).
Proof.
  intro wf. split.
  - intro h. assert (wv : vlevel_wf U v).
    { destruct h as [T e]. exact (proj1 (proj1 (VIsDefEq_levelWF e I))). }
    exact (conj wv (proj1 (projections_untyped_iff wf wv) h)).
  - intros [wv irr]. exact (proj2 (projections_untyped_iff wf wv) irr).
Qed.

Corollary projections_raw_exact {E U v} :
  VEnvWF E -> DefEqInjectivity E ->
  (VIsDefEqU E U [] (projection v 1) (projection v 0) <->
    vlevel_wf U v /\ vlevel_equiv v VLZero).
Proof.
  intros wf inj. rewrite (@projections_raw E U v wf).
  split; intros [wv h]; split; [exact wv| |exact wv|].
  - exact (proj1 (@erased_exact E U v wf inj wv) h).
  - exact (@erased_zero E U v h).
Qed.

Print Assumptions projections_raw.
Print Assumptions projections_raw_exact.

(** The same argument closes the equation between genuinely dependent
    branches at distinct fibres P L and P R. Their typing rules are
    connected by congruence at the two proof constructors. *)
Section ClosedBranches.
Import ProofBranches.Branches Elimination.Elim.

Theorem dependent_closed_iff {E U v} :
  Base E -> VEnvWF E -> vlevel_wf U v ->
  (VIsDefEqU E U [] (bind v (VBVar 1)) (bind v (VBVar 0)) <->
    erased_instances E U v).
Proof.
  intros h wf wv. rewrite <- (dependent_iff h wf wv).
  pose proof (dependent_wf h wv) as wg.
  apply (@shares_enclose E U [] (ctx v) (VBVar 1) (VBVar 0) wf wg).
  apply (@shares_variable E U (ctx v) 1 (family 2 L) (VBVar 0) wf wg).
  - unfold ctx; vlk.
  - exact (VDF_defeqDF (VDF_symm (@family_agrees E U v h)) (@snd_typed E U v)).
Qed.

Corollary dependent_closed_exact {E U v} :
  Base E -> VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (VIsDefEqU E U [] (bind v (VBVar 1)) (bind v (VBVar 0)) <-> safe_target U v = true).
Proof.
  intros h wf inj wv.
  rewrite (dependent_closed_iff h wf wv), (@erased_exact E U v wf inj wv).
  unfold safe_target. rewrite Nat.eqb_eq. split.
  - intro eq. exact (eq (repeat 1 U)).
  - exact (strat_rank_zero wv).
Qed.
End ClosedBranches.

Corollary projections_all_ones {E U v} :
  VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (VIsDefEqU E U [] (projection v 1) (projection v 0) <-> safe_target U v = true).
Proof.
  intros wf inj wv. rewrite (projections_untyped_exact wf inj wv).
  unfold safe_target. rewrite Nat.eqb_eq. split.
  - intro eq. exact (eq (repeat 1 U)).
  - exact (strat_rank_zero wv).
Qed.

Print Assumptions dependent_closed_iff.
Print Assumptions dependent_closed_exact.
Print Assumptions projections_all_ones.
