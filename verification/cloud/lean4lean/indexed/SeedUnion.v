(** Count distinct bare expansions and a disjoint operator prefix
    by lookup keys. Shadowed declarations need not be excluded from
    the environment. Every counted entry is visible at its own key. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import PrefixMatchAlias PrefixMatchBridge SeedGraph SeedMeter.
From Joint Require ReferenceWhnf SeedBudget.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma visible env k z : linked env k z ->
  forall d, In d (expansion z) -> find_decl (decl_name d) env=Some d.
Proof.
  induction z as [t|n s T z ih|r z ih] in k|-*;intros hit d mem.
  - contradiction.
  - cbn [expansion] in mem. destruct (ReferenceWhnf.opens s);[|contradiction].
    destruct hit as [head tail]. destruct mem as [<-|inside].
    + destruct s;exact head.
    + exact (ih 0 tail d inside).
  - exact (ih k (proj2 hit) d mem).
Qed.

Lemma keys env ds : NoDup ds ->
  (forall d, In d ds -> find_decl (decl_name d) env=Some d) ->
  NoDup (map decl_name ds).
Proof.
  induction 1 as [|d ds fresh _ ih];intro look;[constructor|].
  constructor;[|apply ih;intros x mem;exact (look x (or_intror mem))].
  intro mem. apply in_map_iff in mem as [x [eq in_tail]].
  pose proof (look x (or_intror in_tail)) as other.
  rewrite eq,(look d (or_introl eq_refl)) in other. injection other as <-.
  contradiction.
Qed.

Theorem disjoint env k z r : linked env k z -> installed env r ->
  (forall n,In n (map decl_name (expansion z)) -> In n (SeedBudget.names r) -> False) ->
  length (expansion z)+length (SeedBudget.names r)<=length env.
Proof.
  intros hit ins apart.
  destruct (SeedMeter.distinct hit) as [nd sub].
  destruct (SeedBudget.distinct ins) as [no inside].
  assert (both:NoDup (map decl_name (expansion z) ++ SeedBudget.names r)).
  { apply NoDup_app;[exact (keys nd (visible hit))|exact no|exact apart]. }
  assert (inc:incl (map decl_name (expansion z) ++ SeedBudget.names r) (map decl_name env)).
  { apply incl_app;[exact (incl_map decl_name sub)|exact inside]. }
  pose proof (NoDup_incl_length both inc) as count.
  now rewrite length_app,!length_map in count.
Qed.

Theorem union_bound env tr E k z r : certified env tr E ->
  linked env k z -> installed env r ->
  (forall n,In n (map decl_name (expansion z)) -> In n (SeedBudget.names r) -> False) ->
  length (expansion z)+length (SeedBudget.names r)<=length env.
Proof. intros _ hit ins. exact (disjoint hit ins). Qed.

Print Assumptions visible.
Print Assumptions keys.
Print Assumptions disjoint.
Print Assumptions union_bound.
