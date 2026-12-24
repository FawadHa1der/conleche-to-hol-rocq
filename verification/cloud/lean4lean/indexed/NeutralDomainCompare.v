(** Header, comparison and universe guard have independent
    thresholds. Failure of the header conversion has priority. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree DomainTreeGrade DomainTreeAdmit DomainTreePrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import NeutralDomain.

Definition test_a f a := if S (charge a) <=? f then Accept (good a) else Decline OutOfFuel.
Definition test_t f t := if 4 + fee t <=? f then Accept (agrees t) else Decline OutOfFuel.
Definition budget_t t := 3 + total t.
Definition need a t :=
  if good a then Nat.max (S (charge a)) (budget_t t) else S (charge a).

Lemma reflexive_bound k : reflexive_fee k <= S k.
Proof. unfold reflexive_fee. destruct (Nat.leb_spec k 118);lia. Qed.

Lemma family_probe n a g : good a = true -> S (width a) <= n ->
  probe (S n) g (family a) (family a) = true.
Proof.
  intros ok le. apply DomainPair.binder.
  - apply ResumeCompare.extends. unfold src. rewrite ok.
    apply (proj2 (LazyThreshold.exact_method Direct (width a) 0 true n g)).
    change (cmp n g (inferred (width a) true) (inferred (width a) true) = Accept true).
    rewrite reflexive_total. pose proof (reflexive_bound (width a)).
    now rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : reflexive_fee (width a) <= n)).
  - destruct n;[lia|reflexivity].
Qed.

Lemma family_cmp n a g : good a = true -> S (width a) <= n ->
  cmp (S n) g (family a) (family a) = Accept true.
Proof. intros ok h. apply ResumeCompare.route_ok,family_probe;assumption. Qed.

Lemma alpha_off a t :
  core_alpha_eq (node (family a) (node atom (allP src t)))
    (node (family a) (node atom (allP dst t))) = false.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:h;[|reflexivity].
  apply core_alpha_sound in h. unfold allP,node in h. cbn [expr_eqb] in h.
  rewrite differs,!andb_false_r in h. discriminate.
Qed.

Lemma tail_cmp n g a t :
  good a = true -> charge a <= S (S n) ->
  cmp (S (S n)) g (node (family a) (node atom (allP src t)))
    (node (family a) (node atom (allP dst t))) =
  if S (fee t) <=? n then Accept (agrees t) else Decline OutOfFuel.
Proof.
  intros ok le. pose proof (minimum a).
  rewrite pi_rule,alpha_off,family_cmp by (assumption||lia).
  unfold cost_pair. cbn [Syntax.bind]. rewrite pi_hard.
  - apply DomainTree.comparison.
  - reflexivity.
  - unfold allP,node. cbn [expr_eqb]. rewrite differs. reflexivity.
Qed.

Theorem comparison f g a t :
  cmp f g (frame src a t) (frame dst a t) = cost_pair (test_a f a) (test_t f t).
Proof.
  destruct f as [|n];[reflexivity|]. unfold frame.
  rewrite different by reflexivity.
  assert (outer : cmp n g (src a) (dst a) = test_a (S n) a) by apply ResumeCost.comparison.
  rewrite outer. unfold test_a. cbn [Nat.leb].
  destruct (Nat.leb_spec (charge a) n);[|reflexivity].
  destruct (good a) eqn:e;[|reflexivity]. pose proof (minimum a).
  destruct n as [|[|n]];try lia. rewrite tail_cmp by assumption. reflexivity.
Qed.

Theorem predicts f g a t :
  probe f g (frame src a t) (frame dst a t) = true <->
  good a = true /\ agrees t = true /\ S (charge a) <= f /\ 4 + fee t <= f.
Proof.
  split.
  - intro h. pose proof (ResumeCompare.route_ok h) as r.
    change (cmp f g (frame src a t) (frame dst a t) = Accept true) in r.
    rewrite comparison in r. unfold test_a,test_t in r.
    destruct (Nat.leb_spec (S (charge a)) f);[|discriminate].
    destruct (good a);[|discriminate].
    destruct (Nat.leb_spec (4 + fee t) f);[|discriminate].
    destruct (agrees t);[auto|discriminate].
  - intros [ok [yes [le more]]]. pose proof (minimum a). destruct f as [|[|[|n]]];try lia.
    apply DomainPair.binder;[apply ResumeFamily.route_exact;split;[exact ok|unfold charge in le;lia]|].
    apply DomainPair.binder;[apply family_probe;auto;lia|].
    apply DomainPair.binder;[destruct n;[lia|reflexivity]|].
    apply DomainTree.route_exact;split;[exact yes|lia].
Qed.

Theorem guard f a t :
  quick f (height a t) =
    if 3 + spine t <=? f then Accept true else Decline OutOfFuel.
Proof.
  unfold quick,budget,height,levelF,levelA,level_of,top.
  cbn [level_has_meta ZeroFuel.cost right_cost zero].
  rewrite !ZeroFuel.guard_meta,guard_meta,guard_cost,guard_zero. reflexivity.
Qed.

Print Assumptions reflexive_bound.
Print Assumptions family_probe.
Print Assumptions family_cmp.
Print Assumptions alpha_off.
Print Assumptions tail_cmp.
Print Assumptions comparison.
Print Assumptions predicts.
Print Assumptions guard.
