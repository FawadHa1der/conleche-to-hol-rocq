(** The universe and shape test used by LeanPort.Inductive.
    Accept false chooses small elimination. It does not mean that the
    enclosing inductive admission rejects or even finishes checking. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes SemanticModel InductiveUtils Inductive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** The semantics here is precisely Universes.level_eval, including its
    zero convention for LMVar. Translation to VLevel excludes metavariables. *)
Lemma zero_possible u rho :
  level_eval rho u = 0 -> level_never_zero u = false.
Proof.
  induction u; cbn [level_eval level_never_zero]; try reflexivity; try discriminate.
  - intro h. apply orb_false_iff. split; [apply IHu1|apply IHu2]; lia.
  - destruct (level_eval rho u2); [auto|lia].
Qed.

(** A single common witness works even for maxima with shared parameters.
    In the imax case a zero right argument annihilates the left. *)
Lemma zero_realized u rho :
  (forall n, rho n = 0) -> level_never_zero u = false -> level_eval rho u = 0.
Proof.
  intro all_zero. induction u; cbn [level_eval level_never_zero];
    try reflexivity; try discriminate.
  - rewrite orb_false_iff. intros [a b]. now rewrite (IHu1 a), (IHu2 b).
  - intro h. now rewrite (IHu2 h).
  - intros _. apply all_zero.
Qed.

Theorem never_zero_exact u :
  level_never_zero u = true <-> forall rho, 0 < level_eval rho u.
Proof.
  split.
  - intros h rho. destruct (level_eval rho u) eqn:e; [|lia].
    rewrite (zero_possible e) in h. discriminate.
  - intro pos. destruct (level_never_zero u) eqn:e; [reflexivity|].
    specialize (pos (fun _ => 0)). rewrite (@zero_realized u _ (fun _ => eq_refl) e) in pos.
    lia.
Qed.

(** Every mutual block is covered, regardless of the number of constructors
    on each member. In a one-type block, require at least two constructors. *)
Definition branching (st : ind_stats) :=
  forall t, stats_types st = [t] -> 2 <= List.length (spec_ctors (checked_spec t)).

Lemma branching_two st t a b rest :
  stats_types st = [t] -> spec_ctors (checked_spec t) = a :: b :: rest ->
  branching st.
Proof. intros one many x h. rewrite one in h. injection h as <-. rewrite many. cbn; lia. Qed.

Lemma branching_mutual st a b rest :
  stats_types st = a :: b :: rest -> branching st.
Proof. intros h x e. rewrite h in e. discriminate. Qed.

Theorem gate_decision fuel env ps st s :
  branching st ->
  large_elimination fuel env ps st s = Accept (level_never_zero (stats_result st)).
Proof.
  intro many. unfold large_elimination.
  destruct (level_never_zero (stats_result st)); [reflexivity|].
  destruct (stats_types st) as [|t [|b rest]] eqn:types; try reflexivity.
  specialize (many t types).
  destruct (spec_ctors (checked_spec t)) as [|a [|b rest]]; cbn in many; lia || reflexivity.
Qed.

Theorem gate_large fuel env ps st s :
  branching st ->
  (large_elimination fuel env ps st s = Accept true <->
   forall rho, 0 < level_eval rho (stats_result st)).
Proof.
  intro many. rewrite (gate_decision _ _ _ _ many), <- never_zero_exact.
  split; congruence.
Qed.

Theorem gate_small fuel env ps st s :
  branching st -> (exists rho, level_eval rho (stats_result st) = 0) ->
  large_elimination fuel env ps st s = Accept false.
Proof.
  intros many [rho h]. rewrite (gate_decision _ _ _ _ many), (zero_possible h).
  reflexivity.
Qed.

Lemma empty_assignment ps n : env_rho_of_ls ps [] n = 0.
Proof.
  induction ps as [|p ps ih]; [reflexivity|].
  cbn. destruct (name_eqb n p); auto.
Qed.

Theorem gate_selector fuel env ps st s v :
  branching st -> vlevel_of_level ps (stats_result st) = Some v ->
  (large_elimination fuel env ps st s = Accept false <->
   exists ls, vlevel_eval ls v = 0).
Proof.
  intros many ok. split.
  - rewrite (gate_decision _ _ _ _ many). injection 1 as h.
    exists []. rewrite (vlevel_of_level_eval ps [] _ ok).
    exact (@zero_realized _ _ (empty_assignment ps) h).
  - intros [ls h]. apply gate_small; [exact many|].
    exists (env_rho_of_ls ps ls). now rewrite <- (vlevel_of_level_eval ps ls _ ok).
Qed.

(** Outside the branching case this is only a necessary condition.
    One constructor can still require checking all its fields. *)
Theorem large_exception fuel env ps st s :
  (exists rho, level_eval rho (stats_result st) = 0) ->
  large_elimination fuel env ps st s = Accept true ->
  exists t, stats_types st = [t] /\ List.length (spec_ctors (checked_spec t)) <= 1.
Proof.
  intros zero large.
  assert (not_many : ~ branching st).
  { intro many. rewrite (gate_small _ _ _ _ many zero) in large. discriminate. }
  destruct (stats_types st) as [|t [|u rest]] eqn:h.
  - exfalso. apply not_many. intros x hx. rewrite h in hx. discriminate.
  - exists t. split; [reflexivity|].
    destruct (spec_ctors (checked_spec t)) as [|a [|b rest]] eqn:e; cbn; try lia.
    exfalso. exact (not_many (branching_two h e)).
  - exfalso. exact (not_many (branching_mutual h)).
Qed.

Print Assumptions zero_possible.
Print Assumptions zero_realized.
Print Assumptions never_zero_exact.
Print Assumptions branching_two.
Print Assumptions branching_mutual.
Print Assumptions gate_decision.
Print Assumptions gate_large.
Print Assumptions gate_small.
Print Assumptions empty_assignment.
Print Assumptions gate_selector.
Print Assumptions large_exception.
