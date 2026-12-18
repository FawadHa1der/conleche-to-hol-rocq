(** Canonical predicates by intersection, avoiding any choice of a
    family of domain candidates or a family of codomain candidates. *)
From Joint Require Export StratKArg.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma dec_replace {U G A i R T} : Dec U G A i R -> CandEq R T -> Dec U G A i T.
Proof.
  intros D. destruct D; intros K.
  - eapply gd_neutral; [eassumption|eassumption|eassumption|].
    intros x. rewrite <- (K x); auto.
  - eapply gd_sort; [eassumption|eassumption|]. intros x. rewrite <- (K x); auto.
  - eapply gd_prop; [eassumption|eassumption|]. intros x. rewrite <- (K x); auto.
  - eapply gd_pi; [eassumption|eassumption|eassumption|eassumption|eassumption
    |eassumption|]. intros x. rewrite <- (K x); auto.
Qed.

Lemma dec_canonical {U G A u R} :
  SortedPiCancellation venv_empty -> wf U G -> has U G A (VSort u) ->
  Dec U G A (height U u) R -> Dec U G A (height U u) (Val U G A).
Proof.
  intros pi wg ha d. eapply dec_replace; [exact d|].
  intros x. split.
  - intros H v T ta c.
    pose proof (strat_empty_sort_unique wg ta ha (repeat 1 U)) as eq.
    change (height U v = height U u) in eq; rewrite eq in c.
    apply (dec_unique pi wg (ex_intro _ u ha) d c x); exact H.
  - intros H; exact (H u _ ha d).
Qed.

Lemma shift_val {U G A u} D : Member U G (VSort u) A ->
  forall E, wf U (E ++ D ++ G) ->
  Val U (E ++ D ++ G) (VSort u) (Shift E (Shift D A)).
Proof.
  intros m E w. unfold Shift. rewrite vliftN_comp.
  rewrite app_assoc in *. rewrite <- length_app.
  exact (m (E ++ D) w).
Qed.

Lemma val_here {U G x A} : wf U G -> Member U G A x -> Val U G A x.
Proof.
  intros wg m. pose proof (m [] wg) as h.
  unfold Shift in h; cbn [length] in h. rewrite !vliftN_zero in h. exact h.
Qed.

Lemma pi_fin {U G A B} : Fin U G A -> Fin U (A :: G) B -> Fin U G (VForallE A B).
Proof.
  intros [n ha] [m hb]. exists (S (Nat.max n m)).
  apply (n_wh VRTC_rfl). apply n_pi.
  - exact (norm_mono ha (Nat.le_max_l _ _)).
  - exact (norm_mono hb (Nat.le_max_r _ _)).
Qed.

Print Assumptions dec_canonical.
Print Assumptions shift_val.
