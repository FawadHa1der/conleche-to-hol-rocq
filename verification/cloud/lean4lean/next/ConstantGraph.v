(** Sparse graph semantics with interpreted constants.
    A single interpretation handles arbitrary names and explicit
    lists of level arguments. The four universe requirements are
    precisely those of MarkedSound.Graph.Hierarchy. *)
From LeanPort Require Import Syntax.
From Joint Require Export MarkedEval MarkedSound.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Interpretation.
Variable sorts : VLevel -> Val.
Variable constants : name -> list VLevel -> Val.

Fixpoint denote (s : Assignment) (e : VExpr) : Val :=
  match e with
  | VBVar i => s i
  | VSort u => sorts u
  | VConst c us => constants c us
  | VApp f a => app (denote s f) (denote s a)
  | VLam A b => lam (denote s A) (fun x => denote (push s x) b)
  | VForallE A B => pi (denote s A) (fun x => denote (push s x) B)
  end.

Lemma denote_regular e : regular (fun s => denote s e).
Proof.
  induction e; cbn [denote].
  - split; [intros s t H; apply H|intros J p s H T; apply T].
  - apply regular_fixed.
  - apply regular_fixed.
  - split.
    + intros s t H. exact (app_mono (increasing IHe1 H) (increasing IHe2 H)).
    + intros J p s H T. eapply eqv_trans.
      * exact (app_congr (directed IHe1 H T) (directed IHe2 H T)).
      * exact (app_sup (regular_chain IHe1 H) (regular_chain IHe2 H)).
  - exact (regular_bind (@lam_mono) (@lam_sup) IHe1 IHe2).
  - exact (regular_bind (@pi_mono) (@pi_sup) IHe1 IHe2).
Qed.

Lemma denote_cont s e : continuous (fun x => denote (push s x) e).
Proof. exact (@regular_cont _ s (denote_regular e)). Qed.

(** A constant interpretation is independent of the term assignment.
    The shift and substitution arguments thus work for arbitrary
    values, including nonempty graphs. *)
Lemma denote_shift s t e m k :
  (forall i, eqv (s (vliftVar m i k)) (t i)) ->
  eqv (denote s (vliftN m k e)) (denote t e).
Proof.
  revert s t k. induction e; intros s t k H; cbn [vliftN denote].
  - apply H.
  - apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2]; exact H.
  - apply lam_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2, shift_push. exact H.
  - apply pi_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2, shift_push. exact H.
Qed.

Lemma denote_lift s e : eqv (denote s (vlift e)) (denote (SparseEval.tail s) e).
Proof.
  apply denote_shift. intro i. unfold vliftVar.
  replace (i <? 0) with false by (symmetry; apply Nat.ltb_ge; lia). apply eqv_refl.
Qed.

Lemma denote_subst s t u e :
  (forall i, eqv (denote s (u i)) (t i)) ->
  eqv (denote s (vsubst u e)) (denote t e).
Proof.
  revert s t u. induction e; intros s t u H; cbn [vsubst denote].
  - apply H.
  - apply eqv_refl.
  - apply eqv_refl.
  - apply app_congr; [apply IHe1|apply IHe2]; exact H.
  - apply lam_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2. intros [|i]; [apply eqv_refl|].
    eapply eqv_trans; [apply denote_lift|apply H].
  - apply pi_congr; [apply IHe1; exact H| |apply denote_cont].
    intros x _. apply IHe2. intros [|i]; [apply eqv_refl|].
    eapply eqv_trans; [apply denote_lift|apply H].
Qed.

Lemma denote_inst s e x :
  eqv (denote s (vinst0 e x)) (denote (push s (denote s x)) e).
Proof. rewrite vinst_eq_vsubst. apply denote_subst. intros [|i]; apply eqv_refl. Qed.

Fixpoint Env (G : list VExpr) (s : Assignment) : Prop :=
  match G with
  | [] => True
  | A :: H => Env H (SparseEval.tail s) /\ El (denote (SparseEval.tail s) A) (s 0)
  end.

Definition Valid G e f A := forall s, Env G s ->
  eqv (denote s e) (denote s f) /\ El (denote s A) (denote s e).

Lemma extend G s A x : Env G s -> El (denote s A) x -> Env (A :: G) (push s x).
Proof. exact (fun g a => conj g a). Qed.

Lemma lookup G i A : VLookup G i A -> Valid G (VBVar i) (VBVar i) A.
Proof.
  induction 1 as [A G|A G i B d ih]; intros s [g a]; split; try refine (@eqv_refl _).
  - eapply El_congr; [apply eqv_sym; apply denote_lift|apply eqv_refl|exact a].
  - eapply El_congr; [apply eqv_sym; apply denote_lift|apply eqv_refl|exact (proj2 (ih _ g))].
Qed.

Lemma abstraction G A C e f u B :
  Valid G A C (VSort u) -> Valid (A :: G) e f B ->
  Valid G (VLam A e) (VLam C f) (VForallE A B).
Proof.
  intros h a s g. cbn [denote]. split.
  - eapply lam_congr; [exact (proj1 (h _ g))| |apply denote_cont].
    intros x t. exact (proj1 (a _ (extend g t))).
  - apply lam_el; [apply denote_cont|].
    intros x t. exact (proj2 (a _ (extend g t))).
Qed.

Lemma expand G e A B :
  Valid G e e (VForallE A B) ->
  Valid G (VLam A (VApp (vlift e) (VBVar 0))) e (VForallE A B).
Proof.
  intros h s g. pose proof (proj2 (h _ g)) as t.
  assert (q : eqv (denote s (VLam A (VApp (vlift e) (VBVar 0)))) (denote s e)).
  { eapply eqv_trans; [|exact (@eta _ _ _ (@denote_cont s B) t)].
    apply eqv_sym. cbn [denote]. eapply lam_congr; [apply eqv_refl| |].
    - intros x a. apply app_congr;
        [apply eqv_sym; exact (@denote_lift (push s x) e)|apply eqv_refl].
    - exact (@denote_cont s (VApp (vlift e) (VBVar 0))). }
  split; [exact q|]. eapply El_congr; [apply eqv_refl|apply eqv_sym; exact q|exact t].
Qed.

(** The two level lists in an instance of the constant rule can
    differ. Require both congruence and typing of the actual value
    in the instantiated signature. The extra equations are checked
    separately and do not justify the signature lookup. *)
Definition signature E := forall W c ci us vs,
  venv_constants E c = Some ci ->
  Forall (vlevel_wf W) us -> Forall (vlevel_wf W) vs ->
  length us = vc_uvars ci -> Forall2 vlevel_equiv us vs ->
  forall s, eqv (constants c us) (constants c vs) /\
    El (denote s (vinstL us (vc_type ci))) (constants c us).

Definition rules E := forall W G df ks, venv_defeqs E df ->
  Forall (vlevel_wf W) ks -> length ks = vdf_uvars df ->
  Valid G (vinstL ks (vdf_lhs df)) (vinstL ks (vdf_rhs df)) (vinstL ks (vdf_type df)).

Theorem sound E W G e f A :
  Graph.Hierarchy sorts -> signature E -> rules E -> VIsDefEq E W G e f A -> Valid G e f A.
Proof.
  intros H lookup_const extra h. induction h.
  - now apply lookup.
  - intros s g. destruct (IHh _ g) as [q t]. split; [now apply eqv_sym|].
    eapply El_congr; [apply eqv_refl|exact q|exact t].
  - intros s g. destruct (IHh1 _ g) as [q t]. split; [|exact t].
    eapply eqv_trans; [exact q|exact (proj1 (IHh2 _ g))].
  - intros s g. split; [apply (Graph.respect H); assumption|apply (Graph.step H)].
  - intros s g. cbn [denote]. eapply lookup_const; eassumption.
  - intros s g. destruct (IHh1 _ g) as [q t]. destruct (IHh2 _ g) as [p r].
    split; [exact (@app_congr _ _ _ _ q p)|].
    eapply El_congr; [apply eqv_sym; apply denote_inst|apply eqv_refl|].
    exact (@app_el _ _ _ _ (@denote_cont s B) t r).
  - eapply abstraction; eassumption.
  - intros s g. cbn [denote]. split.
    + eapply pi_congr; [exact (proj1 (IHh1 _ g))| |apply denote_cont].
      intros x t. exact (proj1 (IHh2 _ (extend g t))).
    + eapply (Graph.formation H); [exact (proj2 (IHh1 _ g))|].
      intros x t. exact (proj2 (IHh2 _ (extend g t))).
  - intros s g. destruct (IHh2 _ g) as [q t]. split; [exact q|].
    eapply El_congr; [exact (proj1 (IHh1 _ g))|apply eqv_refl|exact t].
  - intros s g. pose proof (proj2 (IHh2 _ g)) as t.
    pose proof (@beta _ _ _ (@denote_cont s e) t) as b. split.
    + eapply eqv_trans; [exact b|apply eqv_sym; apply denote_inst].
    + eapply El_congr; [apply eqv_sym; apply denote_inst|apply eqv_sym; exact b|].
      exact (proj2 (IHh1 _ (extend g t))).
  - now apply expand.
  - intros s g. split; [|exact (proj2 (IHh2 _ g))].
    exact (@Graph.irrelevant sorts H _ _ _ (proj2 (IHh1 _ g)) (proj2 (IHh2 _ g)) (proj2 (IHh3 _ g))).
  - eapply extra; eassumption.
Qed.

Lemma env_empty G : Env G (fun _ _ => False).
Proof. induction G; [exact I|split; [exact IHG|apply SparseSound.empty_el]]. Qed.

(** Equality in a context can be tested at the all-empty assignment
    without any information about the hidden common type. *)
Theorem closed_eq E W G e f :
  Graph.Hierarchy sorts -> signature E -> rules E ->
  VIsDefEqU E W G e f ->
  eqv (denote (fun _ _ => False) e) (denote (fun _ _ => False) f).
Proof.
  intros H sig extra [A h]. exact (proj1 (sound H sig extra h (env_empty G))).
Qed.
End Interpretation.

(** With the empty interpretation the previous raw semantics is
    recovered by definitional equality. *)
Lemma empty_denotation sorts :
  denote sorts (fun _ _ _ => False) = MarkedEval.denote sorts.
Proof. reflexivity. Qed.

Print Assumptions denote_regular.
Print Assumptions denote_cont.
Print Assumptions denote_shift.
Print Assumptions denote_lift.
Print Assumptions denote_subst.
Print Assumptions denote_inst.
Print Assumptions extend.
Print Assumptions lookup.
Print Assumptions abstraction.
Print Assumptions expand.
Print Assumptions sound.
Print Assumptions env_empty.
Print Assumptions closed_eq.
Print Assumptions empty_denotation.
