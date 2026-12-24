(** Completeness of lazy route at every successful alias comparison in
    BinderFuel. No bound on beta wrappers, binder depth, or fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations.
From Joint Require Import Singleton LimitGate BodyChecks BodyConvertedChecks
  BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult PositiveCompare LazyCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition probe f := LazyCompare.route NormalReduction f env [alpha].
Definition methods_at n := inference_only (checker n env [alpha]).

Lemma delta n g d :
  follow (methods_at (S (S n))) (S (S n)) env [alpha] g (S (S (S n)))
    (domain true) (alias d) = (count d <=? S (S n)).
Proof. destruct d,n;reflexivity. Qed.

Lemma fresh n g t s : core_alpha_eq t s = true ->
  probe (S n) g t s = true.
Proof. intro h. unfold probe. cbn [LazyCompare.route]. now rewrite h. Qed.

Lemma head n g d j : fee d j true <= n ->
  probe n g (domain true) (wrappers j (alias d)) = true.
Proof.
  unfold fee,charge. intros h.
  destruct n as [|[|[|n]]];try lia.
  assert (via_ok : via (methods_at (S (S n))) (S (S n)) env [alpha] g
                   (domain true) (wrappers j (alias d)) = true).
  { unfold via.
    assert (irr : core_proof_irrel (methods_at (S (S n))) (S (S n)) g
                    (domain true) (wrappers j (alias d)) = Accept None)
      by reflexivity.
    assert (tr : core_is_true (wrappers j (alias d)) = false)
      by (destruct j,d;reflexivity).
    assert (wh : whnf_core_method (methods_at (S (S n))) true g (domain true)
                = Accept (domain true)) by reflexivity.
    rewrite irr,tr,wh.
    change (whnf_core_method (methods_at (S (S n))) true g (wrappers j (alias d)))
      with (read_head (S (S n)) g (wrappers j (alias d))).
    rewrite exposed_head.
    rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : expose d j <= S (S n))).
    rewrite delta,(proj2 (Nat.leb_le _ _) (ltac:(lia) : count d <= S (S n))).
    reflexivity. }
  change ((if core_alpha_eq (domain true) (wrappers j (alias d))
            then true else via (methods_at (S (S n))) (S (S n)) env [alpha] g
                    (domain true) (wrappers j (alias d))) = true).
  rewrite via_ok. now destruct (core_alpha_eq _ _).
Qed.

Lemma binder n g a t s : core_alpha_eq a a = true ->
  probe n (push_binding g a None) t s = true ->
  probe (S n) g (node a t) (node a s) = true.
Proof.
  intro h. destruct n;[discriminate|].
  intro p. unfold probe,node. cbn [LazyCompare.route].
  destruct (core_alpha_eq (EPi _ _ _ _) _);[reflexivity|]. now rewrite h.
Qed.

Lemma descend k d j : forall n g, k + fee d j true <= n ->
  probe n g (products k (domain true)) (products k (wrappers j (alias d))) = true.
Proof.
  induction k;intros n g h.
  - now apply head.
  - destruct n;[lia|]. apply binder;[reflexivity|]. apply IHk. lia.
Qed.

Lemma common k : forall n g, S (k - 123) <= n ->
  probe n g (products k (domain true)) (products k (domain true)) = true.
Proof.
  induction k;intros [|n] g h;try lia.
  - reflexivity.
  - destruct (Nat.leb_spec (S k) 123).
    + apply fresh. rewrite body_alpha. now apply Nat.leb_le.
    + apply binder;[reflexivity|]. apply IHk. lia.
Qed.

Theorem sufficient d k j n g : threshold d k j true <= n ->
  probe n g (inferred k true) (header d k j true) = true.
Proof.
  pose proof (thresholds d k j true) as [low _]. intro h.
  destruct n;[lia|].
  destruct (easy d j true) eqn:e.
  - destruct d,j;try discriminate.
    change (header Direct k 0 true) with (inferred k true).
    destruct (Nat.leb_spec k 118).
    + apply fresh. rewrite header_alpha. now apply Nat.leb_le.
    + apply binder;[reflexivity|]. apply common. lia.
  - rewrite charge_identity in h by exact e.
    apply binder;[reflexivity|]. apply descend. lia.
Qed.

Theorem exact_method d k j ok n g :
  probe n g (inferred k ok) (header d k j ok) = true <->
  cmp n g (inferred k ok) (header d k j ok) = Accept true.
Proof.
  split;[apply route_ok|].
  destruct (easy d j ok) eqn:e.
  - destruct d,ok,j;try discriminate.
    change (header Direct k 0 true) with (inferred k true).
    rewrite reflexive_total.
    destruct (Nat.leb_spec (reflexive_fee k) n);[|discriminate].
    unfold reflexive_fee in *. destruct (Nat.leb_spec k 118);intros _.
    + destruct n;[lia|]. apply fresh. rewrite header_alpha. now apply Nat.leb_le.
    + destruct n;[lia|]. apply binder;[reflexivity|]. apply common. lia.
  - rewrite hard_total by exact e.
    destruct (Nat.leb_spec (S (k + fee d j ok)) n);[|discriminate].
    destruct ok;[|discriminate]. intros _. apply sufficient.
    now rewrite charge_identity by exact e.
Qed.

Definition prior n := PositiveCompare.route NormalReduction n env [alpha].

Lemma prior_head n g d j : 0 < count d ->
  prior n g (domain true) (wrappers j (alias d)) = false.
Proof.
  intro nz. destruct n as [|[|[|n]]];try (destruct j,d;try inversion nz;reflexivity).
  assert (neq : core_alpha_eq (domain true) (wrappers j (alias d)) = false)
    by (destruct j,d;try inversion nz;reflexivity).
  change ((if core_alpha_eq (domain true) (wrappers j (alias d)) then true else
      PositiveCompare.cheap (methods_at (S (S n))) (S (S n)) g
        (domain true) (wrappers j (alias d))) = false).
  rewrite neq. unfold PositiveCompare.cheap.
  assert (irr : core_proof_irrel (methods_at (S (S n))) (S (S n)) g
                   (domain true) (wrappers j (alias d)) = Accept None)
      by reflexivity.
  assert (wh : whnf_core_method (methods_at (S (S n))) true g (domain true)
                = Accept (domain true)) by reflexivity.
  rewrite irr,wh.
  change (whnf_core_method (methods_at (S (S n))) true g (wrappers j (alias d)))
      with (read_head (S (S n)) g (wrappers j (alias d))).
  rewrite exposed_head. destruct (expose d j <=? S (S n)),d;
    try inversion nz;apply andb_false_r.
Qed.

Lemma prior_binder n g a t s :
  expr_eqb t s = false -> prior n (push_binding g a None) t s = false ->
  prior (S n) g (node a t) (node a s) = false.
Proof.
  intros h c.
  change ((if core_alpha_eq (node a t) (node a s) then true else
      prior n g a a && prior n (push_binding g a None) t s) = false).
  rewrite c,andb_false_r. unfold core_alpha_eq.
  destruct (core_alpha 256 _ _) as [[|] rem] eqn:e;[|reflexivity].
  apply core_alpha_sound in e. unfold node in e. cbn [expr_eqb] in e.
  rewrite h,andb_false_r in e. discriminate.
Qed.

Theorem strict d k j n g : 0 < count d ->
  prior n g (inferred k true) (header d k j true) = false.
Proof.
  intro nz. assert (h : easy d j true = false)
    by (destruct d;try inversion nz;reflexivity).
  destruct n;[reflexivity|].
  apply prior_binder;[now apply distinct|].
  generalize (push_binding g (domain true) None). clear g.
  revert n. induction k;intros n g.
  - now apply prior_head.
  - destruct n;[reflexivity|]. apply prior_binder;[now apply distinct|apply IHk].
Qed.

Print Assumptions delta.
Print Assumptions fresh.
Print Assumptions head.
Print Assumptions binder.
Print Assumptions descend.
Print Assumptions common.
Print Assumptions sufficient.
Print Assumptions exact_method.
Print Assumptions prior_head.
Print Assumptions prior_binder.
Print Assumptions strict.
