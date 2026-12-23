(** Soundness with two independent level valuations. The ordinary
    typing rules require only four properties of the interpretation
    of sorts. This isolates the graph argument from the choice of
    universe codes and from the number of valuations. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import GenericRank SelectorTheory Conservative
  SparseEval Marked MarkedEval.
From Joint Require SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Graph.
Section Model.
Variable sorts : VLevel -> Val.

Definition thin u := forall A x y,
  El (sorts u) A -> El A x -> El A y -> eqv x y.

Record Hierarchy : Prop := {
  step : forall u, El (sorts (VLSucc u)) (sorts u);
  respect : forall u v, vlevel_equiv u v -> eqv (sorts u) (sorts v);
  formation : forall u v A B, El (sorts u) A ->
    (forall x, El A x -> El (sorts v) (B x)) ->
    El (sorts (VLIMax u v)) (pi A B);
  irrelevant : thin VLZero
}.

Fixpoint Env (G : list VExpr) (s : Assignment) : Prop :=
  match G with
  | [] => True
  | A :: H => Env H (SparseEval.tail s) /\ El (denote sorts (SparseEval.tail s) A) (s 0)
  end.

Definition Valid G e f A := forall s, Env G s ->
  eqv (denote sorts s e) (denote sorts s f) /\ El (denote sorts s A) (denote sorts s e).

Lemma extend G s A x : Env G s -> El (denote sorts s A) x -> Env (A :: G) (push s x).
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
  assert (q : eqv (denote sorts s (VLam A (VApp (vlift e) (VBVar 0)))) (denote sorts s e)).
  { eapply eqv_trans; [|exact (@eta _ _ _ (@denote_cont sorts s B) t)].
    apply eqv_sym. cbn [denote]. eapply lam_congr; [apply eqv_refl| |].
    - intros x a. apply app_congr;
        [apply eqv_sym; exact (@denote_lift sorts (push s x) e)|apply eqv_refl].
    - exact (@denote_cont sorts s (VApp (vlift e) (VBVar 0))). }
  split; [exact q|]. eapply El_congr; [apply eqv_refl|apply eqv_sym; exact q|exact t].
Qed.

Definition rules E := forall W G df ks, venv_defeqs E df ->
  Forall (vlevel_wf W) ks -> length ks = vdf_uvars df ->
  Valid G (vinstL ks (vdf_lhs df)) (vinstL ks (vdf_rhs df)) (vinstL ks (vdf_type df)).

Theorem sound E W G e f A :
  Hierarchy -> rules E -> VIsDefEq E W G e f A -> Valid G e f A.
Proof.
  intros H extra h. induction h.
  - now apply lookup.
  - intros s g. destruct (IHh _ g) as [q t]. split; [now apply eqv_sym|].
    eapply El_congr; [apply eqv_refl|exact q|exact t].
  - intros s g. destruct (IHh1 _ g) as [q t]. split; [|exact t].
    eapply eqv_trans; [exact q|exact (proj1 (IHh2 _ g))].
  - intros s g. split; [apply (respect H); assumption|apply (step H)].
  - intros s g. split; [apply eqv_refl|apply SparseSound.empty_el].
  - intros s g. destruct (IHh1 _ g) as [q t]. destruct (IHh2 _ g) as [p r].
    split; [exact (@app_congr _ _ _ _ q p)|].
    eapply El_congr; [apply eqv_sym; apply denote_inst|apply eqv_refl|].
    exact (@app_el _ _ _ _ (@denote_cont sorts s B) t r).
  - eapply abstraction; eassumption.
  - intros s g. cbn [denote]. split.
    + eapply pi_congr; [exact (proj1 (IHh1 _ g))| |apply denote_cont].
      intros x t. exact (proj1 (IHh2 _ (extend g t))).
    + eapply (formation H); [exact (proj2 (IHh1 _ g))|].
      intros x t. exact (proj2 (IHh2 _ (extend g t))).
  - intros s g. destruct (IHh2 _ g) as [q t]. split; [exact q|].
    eapply El_congr; [exact (proj1 (IHh1 _ g))|apply eqv_refl|exact t].
  - intros s g. pose proof (proj2 (IHh2 _ g)) as t.
    pose proof (@beta _ _ _ (@denote_cont sorts s e) t) as b. split.
    + eapply eqv_trans; [exact b|apply eqv_sym; apply denote_inst].
    + eapply El_congr; [apply eqv_sym; apply denote_inst|apply eqv_sym; exact b|].
      exact (proj2 (IHh1 _ (extend g t))).
  - now apply expand.
  - intros s g. split; [|exact (proj2 (IHh2 _ g))].
    exact (@irrelevant H _ _ _ (proj2 (IHh1 _ g)) (proj2 (IHh2 _ g)) (proj2 (IHh3 _ g))).
  - eapply extra; eassumption.
Qed.

(** Only the innermost pair of variables uses thinness. The rest
    follows by interpreting the three abstractions. *)
Theorem selectors G v : Hierarchy -> thin v ->
  Valid G (projection v 1) (projection v 0) (projection_type v).
Proof.
  intros H low.
  assert (S : Valid G (VSort v) (VSort v) (VSort (VLSucc v))).
  { intros s g. split; [apply eqv_refl|apply (step H)]. }
  pose proof (lookup (VLookupZero (VSort v) G)) as X.
  pose proof (lookup (VLookupSucc (VBVar 0) (VLookupZero (VSort v) G))) as Y.
  refine (abstraction S (abstraction X (abstraction Y _))).
  intros s [[[_ a] x] y]. split; [exact (low _ _ _ a x y)|exact x].
Qed.
End Model.
End Graph.


Lemma marked_thin n m ls js u :
  vlevel_eval ls u <= n -> Graph.thin (marked_sorts n m ls js) u.
Proof.
  intros low A x y a b c.
  exact (@m_thin n m _ _ x y A low a b c).
Qed.

Lemma marked_hierarchy n m ls js : Graph.Hierarchy (marked_sorts n m ls js).
Proof.
  constructor.
  - intro u. apply m_sort.
  - intros u v h. unfold marked_sorts. rewrite (h ls), (h js). apply eqv_refl.
  - intros u v A B. apply m_pi.
  - apply marked_thin, Nat.le_0_l.
Qed.

Definition Env n m ls js := Graph.Env (marked_sorts n m ls js).
Definition Valid n m ls js G e f A :=
  forall s, Env n m ls js G s -> eqv (eval n m ls js s e) (eval n m ls js s f) /\
    El (eval n m ls js s A) (eval n m ls js s e).
Definition valid_rules n m E := forall ls js, Graph.rules (marked_sorts n m ls js) E.

Lemma env_empty n m ls js G : Env n m ls js G (fun _ _ => False).
Proof. induction G; [exact I|split; [exact IHG|apply SparseSound.empty_el]]. Qed.

Theorem marked_sound {n m E W G e f A} :
  valid_rules n m E -> VIsDefEq E W G e f A -> forall ls js, Valid n m ls js G e f A.
Proof. intros r h ls js. exact (Graph.sound (marked_hierarchy n m ls js) (r ls js) h). Qed.

Lemma minimal_rules {n m W v} :
  (forall ls, vlevel_eval ls v <= n) -> valid_rules n m (minimal W v).
Proof.
  intros bound ls js U G df ks [->|[]] _ _.
  apply (@Graph.selectors _ G (vlevel_inst ks v) (marked_hierarchy n m ls js)).
  apply marked_thin. rewrite vlevel_inst_eval. apply bound.
Qed.

Theorem minimal_sound {n m W v U G e f A} :
  (forall ls, vlevel_eval ls v <= n) -> VIsDefEq (minimal W v) U G e f A ->
  forall ls js, Valid n m ls js G e f A.
Proof. intros b h. exact (@marked_sound n m _ _ _ _ _ _ (minimal_rules b) h). Qed.

Print Assumptions Graph.lookup.
Print Assumptions Graph.abstraction.
Print Assumptions Graph.expand.
Print Assumptions Graph.sound.
Print Assumptions Graph.selectors.
Print Assumptions marked_thin.
Print Assumptions marked_hierarchy.
Print Assumptions env_empty.
Print Assumptions marked_sound.
Print Assumptions minimal_rules.
Print Assumptions minimal_sound.
