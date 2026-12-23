(** A universe-polymorphic version of HighObserver. Keep the generic
    argument intact through reduction. Instantiating the universe before
    checking for type loss can change the answer. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Spectrum Universal Observe Stuck Guard Compatible.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition inert u e := VApp (VApp e (VSort u)) (VSort u).
Definition test u t := inert u (render (observe t)).
Definition end_at u := VApp (VSort u) (VSort u).

Lemma render_levels ks t : vinstL ks (render t) = render t.
Proof. induction t; cbn; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.

Lemma test_levels ks u t :
  vinstL ks (test u t) = test (vlevel_inst ks u) t.
Proof. unfold test, inert. cbn [vinstL]. now rewrite render_levels. Qed.

Local Abbreviation closed := (@Arrows.scoped unit 0).
Definition between_at E W pat (R:VExpr -> VExpr -> Prop) :=
  (forall x y, VWHRedS E W pat [] x y -> R x y) /\
  (forall x y, R x y -> VParRedTS E W pat [] x y).

Lemma head_at E W pat : between_at E W pat (VWHRedS E W pat []).
Proof. split; intros x y h; [exact h|exact (VWHRedS_parRedS h)]. Qed.

Lemma full_at E W pat : between_at E W pat (VParRedTS E W pat []).
Proof. split; intros x y h; [exact (VWHRedS_parRedS h)|exact h]. Qed.

Lemma inert_type E W u t P :
  VEnvWF E -> at_number E 1 -> vlevel_wf W u -> closed t ->
  VHasType E W [] P (VSort VLZero) -> VHasType E W [] (inert u (render t)) P.
Proof.
  intros wf one wu sc p. assert (wg : VCtxWF E W []) by exact I.
  pose proof (VHasType_sort E W [] u wu) as ty.
  pose proof (VHasType_sort E W [] (VLSucc u) wu) as a.
  assert (arrow : forall B, VHasType E W [] B (VSort VLZero) ->
    VHasType E W [] (VForallE (VSort (VLSucc u)) (vlift B)) (VSort VLZero)).
  { intros B q. exact (strat_prop_product (VIsDefEq_sort_r wf wg a) a
      (VIsDefEq_weak _ (VEnvWF_closed wf) q)). }
  pose proof (VHasType_app (render_prop wf one wg sc (arrow _ (arrow _ p))) ty) as f.
  rewrite vinst0_vlift in f. pose proof (VHasType_app f ty) as out.
  now rewrite vinst0_vlift in out.
Qed.

Section Observation.
Context {E:VEnv} {W:nat} {pat:VPatRel} {R:VExpr -> VExpr -> Prop}
  (bounds:between_at E W pat R) (u:VLevel) {t:tm unit} (sc:closed t).
Local Abbreviation par := (VParRedTS E W vpat_empty []).

(** The two inert arguments only participate after a genuine return.
    As in HighObserver, [return_rigid] invokes standardization. *)
Lemma alternatives z : VParRedTS E W pat [] (test u t) z ->
  (exists a, closed a /\ z = inert u (render a)) \/
  (wh_halts t /\ z = end_at u).
Proof.
  pose (stage := fun z =>
    (exists f, par (render (observe t)) f /\ z = inert u f) \/
    (wh_halts t /\ z = end_at u)).
  assert (pure : forall z, stage z -> constant_free z).
  { intros y [[f [p ->]]|[_ ->]]; [|exact (conj I I)].
    apply parallel_image in p. destruct p as [a [_ <-]].
    exact (conj (conj (render_free a) I) I). }
  assert (next : forall x y, stage x -> VParRed x y -> stage y).
  { intros x y [[f [p ->]]|[h ->]] r.
    - inversion r as [| | |g g' a a' r1 r2| | |]; subst.
      inversion r2; subst.
      inversion r1 as [| | |f' target a b rf ra| | |A b b' x' y' rb rx]; subst.
      + inversion ra; subst. left. exists target. split; [|reflexivity].
        exact (VRTC_tail p (proj2 (VParRedT_vpat_empty_iff E W [] _ _) rf)).
      + destruct (return_rigid sc p) as [halt ->].
        inversion rb; subst. inversion rx; subst. right. exact (conj halt eq_refl).
    - inversion r as [| | |g g' a a' r1 r2| | |]; subst.
      inversion r1; subst. inversion r2; subst. right. exact (conj h eq_refl). }
  intro path. assert (out:stage z).
  { induction path as [|x y _ ih h].
    - left. eexists. exact (conj VRTC_rfl eq_refl).
    - exact (next _ _ ih (proj1 (VParRedT_vpat_empty_iff E W [] _ _)
        (pure_parallel h (pure _ ih)))). }
  destruct out as [[e [r ->]]|h]; [|now right].
  destruct (parallel_scoped (observe_scoped sc) r) as [a [sa <-]].
  left. now exists a.
Qed.

Theorem endpoint_reached : R (test u t) (end_at u) <-> wh_halts t.
Proof.
  split.
  - intro h. destruct (alternatives (proj2 bounds _ _ h)) as [[a [_ e]]|[halt _]].
    + discriminate.
    + exact halt.
  - intro h. apply (proj1 bounds).
    exact (VWHRedS_app (VSort u) (guard_return E W pat [] (VSort u) (observe_returns sc h))).
Qed.

Context (wf:VEnvWF E) (one:at_number E 1) (wu:vlevel_wf W u).

Theorem failure_at :
  (exists y, R (test u t) y /\ ~ VExprWF E W [] y) <->
  wh_halts t /\ ~ VExprWF E W [] (end_at u).
Proof.
  split.
  - intros [y [r b]]. destruct (alternatives (proj2 bounds _ _ r)) as [[a [sa ->]]|[h ->]].
    + exfalso. apply b. exists strat_bottom. exact (inert_type wf one wu sa (strat_bottom_typed E W [])).
    + exact (conj h b).
  - intros [h e]. exists (end_at u). exact (conj (proj2 endpoint_reached h) e).
Qed.

Theorem keeps_at P : VHasType E W [] P (VSort VLZero) ->
  ((forall y, R (test u t) y -> VHasType E W [] y P) <->
   (wh_halts t -> VHasType E W [] (end_at u) P)).
Proof.
  intro p. split; [intros f h; exact (f _ (proj2 endpoint_reached h))|].
  intros keep y r. destruct (alternatives (proj2 bounds _ _ r)) as [[a [sa ->]]|[h ->]].
  - exact (inert_type wf one wu sa p).
  - exact (keep h).
Qed.
End Observation.

Print Assumptions render_levels.
Print Assumptions test_levels.
Print Assumptions head_at.
Print Assumptions full_at.
Print Assumptions inert_type.
Print Assumptions alternatives.
Print Assumptions endpoint_reached.
Print Assumptions failure_at.
Print Assumptions keeps_at.
