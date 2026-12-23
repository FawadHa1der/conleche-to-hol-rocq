(** Validating extra equations in the sparse semantics.

    For a well-formed environment only the two uninstantiated sides
    need to be compared. Use a fixed assignment for term variables
    and range over numerical valuations of level parameters. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import GenericRank Spectrum SelectorTheory SparseEval SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition empty_assignment : Assignment := fun _ _ => False.
Definition agrees n df := forall ls,
  eqv (eval n ls empty_assignment (vdf_lhs df))
      (eval n ls empty_assignment (vdf_rhs df)).

Lemma closed_instance n ls s e ks : vclosed e ->
  eqv (eval n ls s (vinstL ks e))
      (eval n (map (vlevel_eval ls) ks) empty_assignment e).
Proof.
  intro cl. eapply eqv_trans; [apply eval_levels|now apply eval_closed].
Qed.

(** Type membership of the left side comes from the predecessor of
    the equation in the well-formedness derivation. In particular the
    argument never assumes soundness of a rule to justify itself. *)
Lemma extend_rules {n E df} :
  valid_rules n E -> VDefEqWF E df -> agrees n df ->
  valid_rules n (venv_add_defeq E df).
Proof.
  intros old [ty [_ [left [right tp]]]] h W G d ks ls [->|hd] wk len.
  - intros s g. split.
    + eapply eqv_trans; [exact (@closed_instance n ls s _ ks left)|].
      eapply eqv_trans; [apply h|apply eqv_sym; exact (@closed_instance n ls s _ ks right)].
    + eapply El_congr.
      * apply eqv_sym. exact (@closed_instance n ls s _ ks tp).
      * apply eqv_sym. exact (@closed_instance n ls s _ ks left).
      * exact (proj2 (@sparse_sound n _ _ _ _ _ _ old ty _ empty_assignment I)).
  - exact (old W G d ks ls hd wk len).
Qed.

Theorem rules_iff {n E} : VEnvWF E ->
  (valid_rules n E <-> forall df, venv_defeqs E df -> agrees n df).
Proof.
  intro wf. split.
  - intros rules df hd ls.
    exact (proj1 (@sparse_sound n _ _ _ _ _ _ rules (VIsDefEq_extra0 wf hd)
      ls empty_assignment I)).
  - induction wf as [|E c ci F wf ih ty add|E df wf ih ty]; intro all.
    + intros W G d ks ls bad. contradiction.
    + unfold venv_add_const in add. destruct (venv_constants E c); [discriminate|].
      inversion add; subst. exact (ih all).
    + apply extend_rules; [apply ih|exact ty|exact (all df (or_introl eq_refl))].
      intros d hd. exact (all d (or_intror hd)).
Qed.

Print Assumptions closed_instance.
Print Assumptions extend_rules.
Print Assumptions rules_iff.

(** A sufficient decidable test for agreement. Infer a superset of
    the tokens a term can produce. A tag constrains a decoded value.
    An arrow constrains every output irrespective of the finite list
    that led to it. An empty output makes the entire sparse graph empty.
    No reduction, domain inhabitance search or fuel bound is involved. *)
Module Filter.
Inductive shape :=
| Empty | Atomic | Tagged (body : shape) | Arrow (body : shape) | Any.

Fixpoint allows (k : shape) (t : token) : Prop :=
  match k with
  | Empty => False
  | Atomic => t = atom
  | Tagged j => match t with ty s => allows j s | _ => False end
  | Arrow j => match t with arr _ s => allows j s | _ => False end
  | Any => True
  end.

Definition tags k := match k with Empty => Empty | _ => Tagged k end.
Definition arrows k := match k with Empty => Empty | _ => Arrow k end.
Definition decoded k :=
  match k with Tagged j => j | Any => Any | _ => Empty end.
Definition output k :=
  match k with Arrow j => j | Any => Any | _ => Empty end.

Lemma tag_in k t : allows k t -> allows (tags k) (ty t).
Proof. destruct k; tauto. Qed.
Lemma arr_in k F t : allows k t -> allows (arrows k) (arr F t).
Proof. destruct k; tauto. Qed.
Lemma tag_out k t : allows k (ty t) -> allows (decoded k) t.
Proof. destruct k; simpl; intuition discriminate. Qed.
Lemma arr_out k F t : allows k (arr F t) -> allows (output k) t.
Proof. destruct k; simpl; intuition discriminate. Qed.

Definition at_sort n u :=
  match ceiling u with
  | None => Any
  | Some i =>
    if S i <? n then Empty else
    if i <? n then Atomic else
    if i =? n then Tagged Atomic else Tagged Any
  end.

Lemma sort_sound n u ls : sub (U n (vlevel_eval ls u)) (allows (at_sort n u)).
Proof.
  unfold at_sort. pose proof (ceiling_spec u) as spec.
  destruct (ceiling u) as [i|]; [rewrite spec|intros t h; exact I].
  destruct (Nat.ltb_spec (S i) n), (Nat.ltb_spec i n), (Nat.eqb_spec i n);
    try lia; intros [|s|F t] h; cbn [U] in h; try contradiction; try reflexivity; try lia;
    destruct h as [[_ ->]|[lt r]]; try lia; cbn; auto.
Qed.

Fixpoint infer n (G : list shape) e : shape :=
  match e with
  | VBVar i => nth i G Empty
  | VSort u => at_sort n u
  | VConst _ _ => Empty
  | VApp f _ => output (infer n G f)
  | VLam A b => arrows (infer n (decoded (infer n G A) :: G) b)
  | VForallE A B => tags (arrows (decoded (infer n (decoded (infer n G A) :: G) B)))
  end.

Definition fits G (s : Assignment) :=
  forall i, sub (s i) (allows (nth i G Empty)).

Lemma fits_cons G s A k x : fits G s -> sub A (allows k) -> El A x ->
  fits (decoded k :: G) (push s x).
Proof.
  intros ok bound [a _] [|i]; [|exact (ok i)].
  intros t h. apply tag_out. exact (bound _ (a _ h)).
Qed.

Theorem infer_sound n ls e : forall G s, fits G s ->
  sub (eval n ls s e) (allows (infer n G e)).
Proof.
  induction e as [i|u|c us|f hf x hx|A ha b hb|A ha b hb];
    intros G s ok; cbn [infer eval].
  - apply ok.
  - apply sort_sound.
  - intros t h. contradiction.
  - intros t [F [_ a]]. exact (arr_out (hf _ _ ok _ a)).
  - intros [|t|F t] h; try contradiction. apply arr_in.
    exact (hb _ _ (fits_cons ok (ha _ _ ok) (C_el _ F)) _ (proj2 h)).
  - intros [|[|t|F t]|F t] h; try contradiction. apply tag_in, arr_in, tag_out.
    exact (hb _ _ (fits_cons ok (ha _ _ ok) (C_el _ F)) _ (proj2 h)).
Qed.

Definition blank n e :=
  match infer n [] e with Empty => true | _ => false end.
Definition check n df := blank n (vdf_lhs df) && blank n (vdf_rhs df).

Lemma blank_sound n e : blank n e = true ->
  forall ls t, ~ eval n ls empty_assignment e t.
Proof.
  intro b. assert (ok : fits [] empty_assignment) by (intros i t h; contradiction).
  intros ls t h. pose proof (@infer_sound n ls e [] _ ok _ h) as a.
  unfold blank in b. destruct (infer n [] e); try discriminate. exact a.
Qed.

Theorem check_sound n df : check n df = true -> agrees n df.
Proof.
  unfold check. rewrite Bool.andb_true_iff. intros [l r] ls t.
  split; intro h; exfalso; [exact (blank_sound l h)|exact (blank_sound r h)].
Qed.

Theorem check_upper {n E k} :
  VEnvWF E -> (forall df, venv_defeqs E df -> check n df = true) ->
  at_number E k -> k <= n.
Proof.
  intros wf all. apply (sparse_upper wf). apply (rules_iff wf).
  intros df h. now apply check_sound, all.
Qed.

(** Even in the presence of hidden level parameters the syntactic
    test accepts a selector rule exactly at and below the cutoff. *)
Theorem check_selector n W u : check n (selector_at W u) = true <->
  forall ls, vlevel_eval ls u <= n.
Proof.
  pose proof (ceiling_spec u) as spec.
  unfold check, blank, selector_at, projection.
  cbn [vdf_lhs vdf_rhs infer nth]. unfold at_sort.
  destruct (ceiling u) as [i|].
  - assert (b : (forall ls, vlevel_eval ls u <= n) <-> i <= n).
    { split; [intro l; now rewrite <- (spec [])|intros h ls; now rewrite spec]. }
    rewrite b. destruct (Nat.ltb_spec (S i) n), (Nat.ltb_spec i n), (Nat.eqb_spec i n);
      try lia; cbn; split; intro h; try discriminate; try reflexivity; lia.
  - split; [discriminate|]. intro small.
    destruct (spec (S n)) as [ls high]. specialize (small ls). lia.
Qed.
End Filter.

Print Assumptions Filter.sort_sound.
Print Assumptions Filter.fits_cons.
Print Assumptions Filter.infer_sound.
Print Assumptions Filter.blank_sound.
Print Assumptions Filter.check_sound.
Print Assumptions Filter.check_upper.
Print Assumptions Filter.check_selector.
