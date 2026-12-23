(** The delay construction in Halting.v has a reducible argument. For
    compatible reduction use two inert arguments instead. Standardization
    ensures no sequence of reductions under binders can forge a return. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Elimination Spectrum Universal Separation Observe Stuck Guard Halting.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).
Definition twice e := VApp (VApp e prop) prop.
Definition check_run t := twice (render (observe t)).

(** The first construction is strategy sensitive. Even for a diverging
    source the argument can be reduced, losing every type in one step. *)
Theorem early_failure E U v pat t :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  vlevel_equiv v (VLSucc VLZero) ->
  VParRedT E 0 pat [] (instrument t) (delay t stuck) /\ untypable E (delay t stuck).
Proof.
  intros w add ev. split.
  - exact (VPRT_app (VParRedT_refl E 0 pat [] _) (VWHRed_parRed (fire E pat))).
  - intros T h. destruct (@VHasType_app_inv E 0 [] _ _ _ (VEnvDeclsWF_to_VEnvWF
      (Elim.step w add)) I h) as [A [B [_ bad]]]. exact (stuck_untyped w add ev bad).
Qed.

Lemma twice_free t : constant_free (twice (render t)).
Proof. exact (conj (conj (render_free t) I) I). Qed.

Lemma twice_typed E U G t P :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G -> Arrows.scoped 0 t ->
  VHasType E U G P prop -> VHasType E U G (twice (render t)) P.
Proof.
  intros wf one wg sc p.
  pose proof (VHasType_sort E U G VLZero I) as ty.
  pose proof (VHasType_sort E U G (VLSucc VLZero) I) as a.
  assert (arrow : forall B, VHasType E U G B prop ->
    VHasType E U G (VForallE (VSort (VLSucc VLZero)) (vlift B)) prop).
  { intros B b. exact (strat_prop_product (VIsDefEq_sort_r wf wg a) a
      (VIsDefEq_weak _ (VEnvWF_closed wf) b)). }
  pose proof (VHasType_app (render_prop wf one wg sc (arrow _ (arrow _ p))) ty) as f.
  rewrite vinst0_vlift in f. pose proof (VHasType_app f ty) as out.
  now rewrite vinst0_vlift in out.
Qed.

Lemma var_rigid E U G i z :
  VStRed E U vpat_empty G (VBVar i) z -> z = VBVar i.
Proof.
  intro h. pose proof (VStRed_parRedS h) as s. clear h.
  induction s as [|x y _ ih r]; [reflexivity|]. subst x.
  inversion r; subst; try contradiction. reflexivity.
Qed.

(** In a standard path to a lambda the operator first returns a lambda
    by weak head, then its body can reduce. Here the first lambda is I
    by determinism, and the only reduct of its body is index zero. *)
Lemma return_rigid E U G t A b :
  Arrows.scoped 0 t ->
  VParRedTS E U vpat_empty G (render (observe t)) (VLam A b) ->
  wh_halts t /\ b = VBVar 0.
Proof.
  intros sc path. pose proof (VParRedTS_vpat_empty_standard path) as s.
  inversion s as [| | | |g x X X' y y' h _ body|]; subst.
  assert (halting : wh_halts t).
  { apply (observe_reflect sc). apply (proj2 (halts_exact E U vpat_empty G _)).
    exists (VLam X y). split; [exact h|apply VWHNF_lam]. }
  assert (id : VWHRedS E U vpat_empty G (render (observe t)) (render identity)).
  { apply weak_head_image. exists identity. exact (conj (observe_returns sc halting) eq_refl). }
  pose proof (VWHRedS_vpat_empty_determ h (@VWHNF_lam E U vpat_empty G X y)
    id (@identity_normal E U G)) as eq.
  injection eq. intros; subst. split; [exact halting|]. exact (var_rigid body).
Qed.

Section Path.
Context {E:VEnv} {t:tm unit} (sc:Arrows.scoped 0 t).
Local Abbreviation par := (VParRedTS E 0 vpat_empty []).
Definition stage z :=
  (exists e, par (render (observe t)) e /\ z = twice e) \/
  (wh_halts t /\ z = stuck).

Lemma stage_free z : stage z -> constant_free z.
Proof.
  intros [[e [p ->]]|[_ ->]].
  - apply parallel_image in p. destruct p as [u [_ <-]]. apply twice_free.
  - exact (conj I I).
Qed.

Lemma stage_step x z : stage x -> VParRed x z -> stage z.
Proof.
  intros [[e [p ->]]|[h ->]] r.
  - inversion r as [| | |f g a a' r1 r2| | |]; subst.
    inversion r2; subst.
    inversion r1 as [| | |f' g' a b rf ra| | |A b b' x' y rb rx]; subst.
    + inversion ra; subst. left. exists g'. split; [|reflexivity].
      exact (VRTC_tail p (proj2 (VParRedT_vpat_empty_iff E 0 [] _ _) rf)).
    + destruct (return_rigid sc p) as [halt ->].
      inversion rb; subst. inversion rx; subst. right. exact (conj halt eq_refl).
  - inversion r as [| | |f g a a' r1 r2| | |]; subst.
    inversion r1; subst. inversion r2; subst. right. exact (conj h eq_refl).
Qed.

Theorem all_stages pat z : VParRedTS E 0 pat [] (check_run t) z -> stage z.
Proof.
  induction 1 as [|x y _ ih h].
  - left. eexists. exact (conj VRTC_rfl eq_refl).
  - exact (stage_step ih (proj1 (VParRedT_vpat_empty_iff E 0 [] _ _)
      (pure_parallel h (stage_free ih)))).
Qed.

Theorem stage_cases pat z : VParRedTS E 0 pat [] (check_run t) z ->
  (exists u, Arrows.scoped 0 u /\ z = twice (render u)) \/
  (wh_halts t /\ z = stuck).
Proof.
  intro p. destruct (all_stages p) as [[e [r ->]]|h]; [|now right].
  destruct (parallel_scoped (observe_scoped sc) r) as [u [su <-]].
  left. now exists u.
Qed.
End Path.

Theorem twice_finish E pat t :
  Arrows.scoped 0 t -> wh_halts t -> VWHRedS E 0 pat [] (check_run t) stuck.
Proof.
  intros sc halt. exact (VWHRedS_app prop (guard_return E 0 pat [] prop (observe_returns sc halt))).
Qed.

Print Assumptions early_failure.
Print Assumptions twice_free.
Print Assumptions twice_typed.
Print Assumptions var_rigid.
Print Assumptions return_rigid.
Print Assumptions stage_free.
Print Assumptions stage_step.
Print Assumptions all_stages.
Print Assumptions stage_cases.
Print Assumptions twice_finish.
