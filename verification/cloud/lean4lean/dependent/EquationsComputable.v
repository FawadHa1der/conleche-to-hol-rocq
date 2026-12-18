(** Kripke finite normalization. Every computable term has a finite tree
    at its own world, without strengthening or dropping fresh variables. *)
From Joint Require Export EquationsNorm.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma good_local {U tab G A i R} : Good U tab G A i R ->
  forall tab', (forall j, j < i -> tab j = tab' j) -> Good U tab' G A i R.
Proof.
  intro H. induction H as
    [G A e k T p n f et
    |G A u T p f et
    |G P A B T p f et
    |G P A B i j R F T p f a b d ihd c ihc et]; intros t h.
  - eapply gd_neutral; eauto.
  - eapply gd_sort; [exact p|exact f|]. rewrite <- h; [exact et|lia].
  - eapply gd_prop; eauto.
  - eapply gd_pi; [exact p|exact f|exact a|exact b| | |exact et].
    + intros D w. apply ihd; [exact w|]. intros; apply h; lia.
    + intros x hx r. apply ihc; [exact hx|exact r|]. intros; apply h; lia.
Qed.

Lemma stack_lookup U k i : i < k -> stack U k i = levelAt U i.
Proof.
  induction k as [|k IH]; [lia|]. intro H. cbn [stack].
  destruct (Nat.eqb_spec i k) as [->|N]; [reflexivity|apply IH;lia].
Qed.

Lemma levelAt_iff {U G A i} : levelAt U i G A <-> exists R, Dec U G A i R.
Proof.
  split; intros [R h]; exists R.
  - exact (good_local h (tab':=levelAt U) (fun j => @stack_lookup U i j)).
  - apply (good_local h). intros j hj. symmetry. apply stack_lookup. exact hj.
Qed.

Lemma dec_fin {U G A i R} : Dec U G A i R -> Fin U G A.
Proof. destruct 1; assumption. Qed.

Lemma dec_elt {U G A i R x} : Dec U G A i R -> R x -> Fin U G x.
Proof.
  intros h r. destruct h as [G A e k T p n f et|G A u T p f et|
    G P A B T p f et|G P A B i j R F T p f a b d c et].
  - apply et. exact r.
  - apply et in r. apply levelAt_iff in r. destruct r as [R h]. exact (dec_fin h).
  - apply et. exact r.
  - exact (proj1 (proj1 (et _) r)).
Qed.

Lemma fin_ne {U G x} : FinNe U G x -> Fin U G x.
Proof. intros [n e]. exists (S n). exact (strat_neutral_norm e). Qed.

Lemma dec_reflect {U G A i R} :
  Dec U G A i R -> wf U G -> forall x, FinNe U G x -> R x.
Proof.
  intros H. induction H as
    [G A e k T p n f et
    |G A u T p f et
    |G P A B T p f et
    |G P A B i j R F T p f a b d ihd c ihc et]; intros wg x hx; apply et.
  - exact (fin_ne hx).
  - apply levelAt_iff. exists (Fin U G).
    eapply gd_neutral; [exact VRTC_rfl| |exact (fin_ne hx)|intros z; reflexivity].
    destruct hx as [n h]. exact (norm_neutral h).
  - exact (fin_ne hx).
  - split; [exact (fin_ne hx)|]. intros z tz rz.
    apply ihc; [exact tz|exact rz|exact wg|].
    pose proof (dec_elt (d [] wg) (rz [] wg)) as hz.
    unfold Shift in hz. cbn [length] in hz. rewrite vliftN_zero in hz.
    destruct hx as [n hn]. destruct hz as [m hm]. exists (Nat.max n m).
    apply n_app; [eapply norm_neu_mono; [exact hn|lia]|eapply norm_mono; [exact hm|lia]].
Qed.

Lemma dec_sort {U G u} :
  Dec U G (VSort u) (S (height U u)) (levelAt U (height U u) G).
Proof.
  eapply gd_sort; [exact VRTC_rfl| |intros z; reflexivity].
  exists 0. exact (n_wh VRTC_rfl (n_sort _ _ _ _)).
Qed.

Lemma val_sort {U G u A} : wf U G -> vlevel_wf U u ->
  Val U G (VSort u) A -> exists R, Dec U G A (height U u) R.
Proof.
  intros wg wu h. apply levelAt_iff.
  exact (h (VLSucc u) _ (@VHasType_sort venv_empty U G u wu) dec_sort).
Qed.

Lemma sort_val {U G u A} : wf U G -> vlevel_wf U u ->
  (exists R, Dec U G A (height U u) R) -> Val U G (VSort u) A.
Proof.
  intros wg wu h v R hv d. apply levelAt_iff in h.
  inversion d; subst;
    match goal with
    | t : steps _ _ (VSort _) _ |- _ =>
      pose proof (VWHNF_whRedS (@VWHNF_sort venv_empty U vpat_empty G u) t) as ex; inversion ex; subst
    end.
  all: try match goal with n : Neutral (VSort _) |- _ => inversion n end.
  all: match goal with
    | eq : CandEq _ (levelAt _ _ _) |- _ => apply eq; exact h
    end.
Qed.

Lemma member_local {U G A x} : wf U G -> Member U G A x -> Val U G A x.
Proof.
  intros wg h. specialize (h [] wg). unfold Shift in h.
  cbn [length] in h. now rewrite !vliftN_zero in h.
Qed.

Lemma member_prefix {U G A x} (D : list VExpr) :
  Member U G A x -> Member U (D ++ G) (Shift D A) (Shift D x).
Proof.
  intros h C w. unfold Shift. rewrite !vliftN_comp.
  rewrite app_assoc in w |- *. specialize (h _ w). unfold Shift in h.
  now rewrite length_app in h.
Qed.

Lemma mem_weak {U G A x D} : wf U G -> wf U (D ++ G) -> has U G x A ->
  Member U G A x -> Member U (D ++ G) (Shift D A) (Shift D x).
Proof. intros _ _ _. apply member_prefix. Qed.

Lemma mem_reflect {U G A x} :
  wf U G -> has U G x A -> FinNe U G x -> Member U G A x.
Proof.
  intros _ _ [n hn] D w u R hu d.
  apply (dec_reflect d w). exists n.
  apply (norm_neu_weak hn). apply VCtxLiftN_zero. reflexivity.
Qed.

Lemma mem_norm {U G A x u} : wf U G -> has U G x A ->
  has U G A (VSort u) -> Member U G (VSort u) A -> Member U G A x -> Fin U G x.
Proof.
  intros w _ h t m.
  destruct (val_sort w (VIsDefEq_sort_r VEnvWF_empty w h)
             (member_local w t)) as [R d].
  exact (dec_elt d (member_local w m h d)).
Qed.

Lemma mem_sort {U G u} : wf U G -> vlevel_wf U u ->
  Member U G (VSort (VLSucc u)) (VSort u).
Proof.
  intros _ hu D w. apply sort_val; [exact w|exact hu|]. eexists. apply dec_sort.
Qed.
Print Assumptions dec_reflect.
Print Assumptions mem_norm.
Print Assumptions mem_sort.
