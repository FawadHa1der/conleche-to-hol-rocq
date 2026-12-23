(** Simultaneous selector rules and equations compatible with every
    sparse model. Finiteness comes from the derivation of VEnvWF,
    even though venv_defeqs is a predicate. Constants and the order
    of insertion are unrestricted subject to that derivation. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import StratClosed GenericRank Spectrum Unbounded
  SelectorTheory SparseSound SparseRules.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition family E := forall df, venv_defeqs E df ->
  (forall n, agrees n df) \/ exists W v, df = selector_at W v.

Definition checked_family E := forall df, venv_defeqs E df ->
  (forall n, Filter.check n df = true) \/ exists W v, df = selector_at W v.

Lemma checked_in_family E : checked_family E -> family E.
Proof.
  intros all df h. destruct (all df h) as [ok|sel]; [|now right].
  left. intro n. exact (Filter.check_sound (ok n)).
Qed.

Definition top_rule E :=
  exists W v, venv_defeqs E (selector_at W v) /\ ceiling v = None.

Definition attained E n := n = 0 \/
  exists W v, venv_defeqs E (selector_at W v) /\ ceiling v = Some n.

(** The lower witness is either the proof-irrelevant level zero or a
    single rule of maximal finite ceiling. Keep agreement at *every*
    higher cutoff, so insertion works without a general monotonicity
    assumption on the graph model. *)
Lemma family_cases E : VEnvWF E -> family E ->
  top_rule E \/ exists n, attained E n /\
    forall k, n <= k -> forall df, venv_defeqs E df -> agrees k df.
Proof.
  induction 1 as [|E c ci F wf ih ty add|E df wf ih ty]; intro fam.
  - right. exists 0. split; [now left|]. intros k b d h. contradiction.
  - unfold venv_add_const in add. destruct (venv_constants E c); [discriminate|].
    inversion add; subst. exact (ih fam).
  - destruct (ih (fun d h => fam d (or_intror h))) as [[W [v [hd top]]]|[n [atn old]]].
    + left. exists W,v. exact (conj (or_intror hd) top).
    + assert (keep : attained (venv_add_defeq E df) n).
      { destruct atn as [z|[W [v [hd c]]]]; [now left|].
        right. exists W,v. exact (conj (or_intror hd) c). }
      destruct (fam df (or_introl eq_refl)) as [ok|[W [v ->]]].
      * right. exists n. split; [exact keep|].
        intros k b d [->|hd]; [apply ok|exact (old k b d hd)].
      * destruct (ceiling v) as [m|] eqn:c.
        -- right. exists (Nat.max n m). split.
           ++ destruct (Nat.max_dec n m) as [->| ->]; [exact keep|].
              right. exists W,v. exact (conj (or_introl eq_refl) c).
           ++ intros k b d [->|hd]; [|exact (old k ltac:(lia) d hd)].
              apply Filter.check_sound, Filter.check_selector.
              pose proof (ceiling_spec v) as s. rewrite c in s.
              intro ls. rewrite s. lia.
        -- left. exists W,v. exact (conj (or_introl eq_refl) c).
Qed.

Lemma selector_member {E W v} : VEnvWF E -> venv_defeqs E (selector_at W v) ->
  match ceiling v with Some n => at_number E n | None => collapsed E end.
Proof.
  intros wf member. pose proof (VIsDefEq_extra0 wf member) as rule.
  pose proof (proj1 (VIsDefEq_levelWF rule I)) as levels.
  exact (proj1 (@selector_spectrum E W v wf (proj1 levels)) (ex_intro _ _ rule)).
Qed.

Lemma top_collapse {E} : VEnvWF E -> top_rule E -> collapsed E.
Proof.
  intros wf [W [v [member c]]]. pose proof (selector_member wf member) as s.
  now rewrite c in s.
Qed.

Lemma attained_selector {E n} : VEnvWF E -> attained E n -> at_number E n.
Proof.
  intros wf [->|[W [v [member c]]]]; [now apply at_zero|].
  pose proof (selector_member wf member) as s. now rewrite c in s.
Qed.

Lemma collapsed_all {E} : VEnvWF E -> collapsed E -> forall k, at_number E k.
Proof.
  intros wf c k. apply (proj2 (projections_untyped_iff wf (strat_numeral_wf k))).
  apply (proj1 (erased_rank_iff wf (strat_numeral_wf k))).
  exact (proj1 (collapse_iff_erasure wf) c 0 _ (strat_numeral_wf k)).
Qed.

Section Spectrum.
Context {E : VEnv} (wf : VEnvWF E) (fam : family E).

Theorem family_spectrum :
  (top_rule E /\ collapsed E) \/
  exists n, attained E n /\ ~ collapsed E /\ (forall k, at_number E k <-> k <= n) /\
            (forall m, valid_rules m E <-> n <= m).
Proof.
  destruct (family_cases wf fam) as [top|[n [a ok]]].
  - left. exact (conj top (top_collapse wf top)).
  - right. exists n. split; [exact a|].
    pose proof (attained_selector wf a) as test.
    assert (above : forall m, n <= m -> valid_rules m E).
    { intros m le. apply (rules_iff wf). exact (ok m le). }
    pose proof (above n (le_n _)) as model.
    split; [intro c; exact (sparse_next wf model (collapsed_all wf c (S n)))|].
    split.
    + intro k. split; [exact (@sparse_upper n E k wf model)|].
      intro le. exact (@downward E n k wf le test).
    + intro m. split; [intro h; exact (sparse_upper wf h test)|exact (above m)].
Qed.

Theorem family_collapse : collapsed E <-> top_rule E.
Proof.
  split; [|exact (top_collapse wf)]. intro c.
  destruct family_spectrum as [[h _]|[n [_ [bad _]]]]; [exact h|contradiction].
Qed.

(** Relative completeness of the hierarchy for this class of theories.
    Failure of the next selector is precisely model validity at n. *)
Theorem family_complete n : valid_rules n E <-> ~ at_number E (S n).
Proof.
  split; [exact (@sparse_next n E wf)|]. intro no.
  destruct family_spectrum as [[_ c]|[k [_ [_ [spec models]]]]].
  - exfalso. exact (no (collapsed_all wf c (S n))).
  - apply models. rewrite spec in no. lia.
Qed.
End Spectrum.

(** For the syntactically certified subclass, checking each declaration
    separately at a fixed bound is necessary as well as sufficient. *)
Theorem checked_exact {E n} : VEnvWF E -> checked_family E ->
  ((forall df, venv_defeqs E df -> Filter.check n df = true) <->
    ~ at_number E (S n)).
Proof.
  intros wf fam. split.
  - intros ok next. pose proof (Filter.check_upper wf ok next). lia.
  - intros no d h. destruct (fam d h) as [ok|[W [v ->]]]; [apply ok|].
    apply Filter.check_selector.
    pose proof (selector_member wf h) as sel. pose proof (ceiling_spec v) as s.
    destruct (ceiling v) as [m|].
    + intro ls. rewrite s. destruct (le_lt_dec m n); [assumption|].
      exfalso. exact (no (@downward E m (S n) wf ltac:(lia) sel)).
    + exfalso. exact (no (collapsed_all wf sel (S n))).
Qed.

Print Assumptions checked_in_family.
Print Assumptions family_cases.
Print Assumptions selector_member.
Print Assumptions top_collapse.
Print Assumptions attained_selector.
Print Assumptions collapsed_all.
Print Assumptions family_spectrum.
Print Assumptions family_collapse.
Print Assumptions family_complete.
Print Assumptions checked_exact.

(** A concrete finite inventory suffices for the Boolean test. Order and
    multiplicity are immaterial. The inventory records extra equations
    only, leaving constants and their lookup unchanged. *)
Definition inventory E (xs : list VDefEq) :=
  forall d, venv_defeqs E d <-> In d xs.

Lemma inventory_exists E : VEnvWF E -> exists xs, inventory E xs.
Proof.
  induction 1 as [|E c ci F wf [xs ih] ty add|E d wf [xs ih] ty].
  - exists []. intro e. reflexivity.
  - unfold venv_add_const in add. destruct (venv_constants E c); [discriminate|].
    inversion add; subst. now exists xs.
  - exists (d :: xs). intro e. cbn. rewrite <- (ih e). intuition congruence.
Qed.

Theorem list_exact {E xs} n :
  VEnvWF E -> checked_family E -> inventory E xs ->
  (forallb (Filter.check n) xs = true <-> ~ at_number E (S n)).
Proof.
  intros wf fam inv. rewrite forallb_forall, <- (checked_exact wf fam).
  split; intros h d hd; apply h; now apply inv.
Qed.

Print Assumptions inventory_exists.
Print Assumptions list_exact.
