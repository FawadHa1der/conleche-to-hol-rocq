(** Full equivalence of successful preparation and admission on
    delay, including crossed selectors and arbitrarily many wrappers
    on either side of the product spine. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition probe f := ResumeCompare.route NormalReduction f env [alpha].

(** Re-entering a pair of binders has exactly the same predicate as
    starting fresh at that pair. No shift in binder depth occurs. *)
Lemma same n g a b c :
  loop (probe n) (methods_at n) n env [alpha] g (S n) (node a b) (node a c) =
    probe (S n) g (node a b) (node a c).
Proof. reflexivity. Qed.

Lemma delayed_compare n g m d k j ok :
  probe (S (S (S n))) g (inferred k ok) (goal m d k j ok) =
  if (k <=? n) && (m <=? n)
    then probe (S (S (S n))) g (inferred k ok) (BinderFuel.header d k j ok) else false.
Proof.
  set (rec := methods_at (S (S n))).
  set (x := inferred k ok). set (y := goal m d k j ok).
  change (probe (S (S (S n))) g x y) with (begin (probe (S (S n))) rec (S (S n)) env [alpha] g x y).
  unfold begin.
  assert (w : whnf_core_method rec true g x = Accept x) by reflexivity.
  assert (p : core_proof_irrel rec (S (S n)) g x y =
      if k <=? n then Accept None else Decline OutOfFuel) by apply irrelevant.
  assert (h : whnf_core_method rec true g y =
      if m <=? n then Accept (BinderFuel.header d k j ok) else Decline OutOfFuel)
    by (exact (ResumeDelay.expose (S (S n)) g (S m) d k j ok)).
  rewrite p,w,h. destruct (k <=? n),(m <=? n);reflexivity.
Qed.

Lemma route_exact f m d k j ok g :
  probe f g (inferred k ok) (goal m d k j ok) = true <->
  ok = true /\ cost m d k j ok <= f.
Proof.
  split.
  - intro h. pose proof (ResumeCompare.route_ok h) as run.
    change (cmp f g (inferred k ok) (goal m d k j ok) = Accept true) in run.
    rewrite ResumeCost.comparison in run. destruct (Nat.leb_spec (cost m d k j ok) f);[|discriminate].
    injection run as ->. auto.
  - intros [-> le]. unfold cost in le. destruct f as [|[|[|n]]];try lia.
    rewrite delayed_compare,(proj2 (Nat.leb_le k n) ltac:(lia)),(proj2 (Nat.leb_le m n) ltac:(lia)).
    apply ResumeCompare.extends. exact (@LazyThreshold.sufficient d k j (S (S (S n))) g ltac:(lia)).
Qed.

Lemma prior_fails f m d k j ok g : easy d j ok = false ->
  LazyThreshold.probe f g (inferred k ok) (goal m d k j ok) = false.
Proof.
  intro h. destruct f as [|[|[|n]]];try (destruct ok;reflexivity).
  set (rec := methods_at (S (S n))).
  set (x := inferred k ok). set (y := goal m d k j ok).
  change (via rec (S (S n)) env [alpha] g x y = false).
  unfold via.
  assert (w : whnf_core_method rec true g x = Accept x) by reflexivity.
  assert (p : core_proof_irrel rec (S (S n)) g x y =
      if k <=? n then Accept None else Decline OutOfFuel) by apply irrelevant.
  assert (z : whnf_core_method rec true g y =
      if m <=? n then Accept (BinderFuel.header d k j ok) else Decline OutOfFuel)
    by (exact (ResumeDelay.expose (S (S n)) g (S m) d k j ok)).
  rewrite p,w,z. destruct (k <=? n),(m <=? n);try reflexivity.
  assert (bad : core_alpha_eq x (BinderFuel.header d k j ok) = false).
  { unfold core_alpha_eq. destruct (core_alpha 256 x _) as [[] rem] eqn:eq;[|reflexivity].
    apply core_alpha_sound in eq. unfold x,inferred,BinderFuel.header in eq.
    rewrite eq_ty in eq. pose proof (@distinct 0 d j ok h) as no. cbn [products] in no. congruence. }
  cbn [follow]. rewrite bad. reflexivity.
Qed.

Print Assumptions same.
Print Assumptions delayed_compare.
Print Assumptions route_exact.
Print Assumptions prior_fails.
