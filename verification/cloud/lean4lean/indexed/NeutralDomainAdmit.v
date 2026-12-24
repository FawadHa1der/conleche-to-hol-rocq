(** A crossed selector in the first binder makes header inference
    reject. Conversion does not reach the proof. Even the last
    universe test is then skipped. *)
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
From Joint Require Import NeutralDomainCompare.

Lemma infer_exact n a t :
  infer (S (S n)) env [alpha] empty_context (frame dst a t) =
  require_at (test_a (S (S n)) a) (ESort (height a t)).
Proof.
  change (test (S (S n)) empty_context (frame dst a t) =
    require_at (test_a (S (S n)) a) (ESort (height a t))).
  rewrite synth. unfold src,dst. rewrite ResumeCost.comparison. reflexivity.
Qed.

Theorem header f a t :
  check_header f env BodyChecks.fresh [alpha] (frame dst a t) =
    require_at (test_a f a) tt.
Proof.
  unfold check_header. rewrite scope_header. destruct f as [|[|n]].
  - reflexivity.
  - pose proof (minimum a). unfold test_a. rewrite (proj2 (Nat.leb_gt (S (charge a)) 1) ltac:(lia)). reflexivity.
  - rewrite infer_exact. unfold test_a,require_at.
    destruct (S (charge a) <=? S (S n)),(good a);try reflexivity.
    cbn [Syntax.bind]. unfold whnf. now rewrite whnf_sort by apply valid.
Qed.

Section Success.
Variable n:nat.
Variable a:trial.
Hypothesis ok:good a = true.
Hypothesis le:S (charge a) <= S (S n).
Variable t:tree.

Lemma first : test_a (S (S n)) a = Accept true.
Proof. unfold test_a. now rewrite (proj2 (Nat.leb_le _ _) le),ok. Qed.

Lemma sort :
  sort_of (checker (S (S n)) env [alpha]) empty_context (frame dst a t) =
    Accept (height a t).
Proof.
  unfold sort_of. pose proof (infer_exact n a t) as h.
  unfold infer in h. rewrite h,first. cbn [require_at Syntax.bind].
  now rewrite whnf_sort by apply valid.
Qed.

Lemma proposition :
  check_proposition (S (S n)) env [alpha] (frame dst a t) =
    if 3 + spine t <=? S (S n) then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition. rewrite infer_exact,first.
  cbn [require_at Syntax.bind]. unfold whnf. rewrite whnf_sort by apply valid.
  change ((z <- level_equiv (S (S n)) (height a t) LZero ;;
    if z then Accept tt else Reject MalformedDeclaration) =
    if 3 + spine t <=? S (S n) then Accept tt else Decline OutOfFuel).
  rewrite ZeroFuel.exact,guard. destruct (3 + spine t <=? S (S n));reflexivity.
Qed.

Lemma after_header :
  admit (S (S n)) env (proposal a t) =
    if budget_t t <=? S (S n) then
      if agrees t then Accept (updated a t) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  unfold proposal,admit. rewrite header,first,proposition. unfold checked_constant.
  rewrite header,first,scope_term. unfold check. rewrite sort.
  pose proof (@witness n a t ltac:(lia)) as w. unfold test in w.
  rewrite w. cbn [require_at Syntax.bind]. unfold defeq.
  rewrite (@supported src a t (or_introl eq_refl)),(@supported dst a t (or_intror eq_refl)).
  cbn [andb]. pose proof (comparison (S (S n)) empty_context a t) as c. unfold cmp in c.
  rewrite c,first. unfold test_t,budget_t,total.
  destruct (Nat.leb_spec (3 + spine t) (S (S n))), (Nat.leb_spec (4 + fee t) (S (S n))),
    (Nat.leb_spec (3 + Nat.max (spine t) (S (fee t))) (S (S n)));try lia;
    destruct (agrees t);reflexivity.
Qed.
End Success.

Theorem admission f a t :
  admit f env (proposal a t) =
    if need a t <=? f then
      if good a && agrees t then Accept (updated a t) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  unfold need. destruct (Nat.leb_spec (S (charge a)) f) as [le|low].
  - destruct (good a) eqn:h.
    + pose proof (minimum a). destruct f as [|[|n]];try lia.
      rewrite after_header by assumption.
      destruct (Nat.leb_spec (budget_t t) (S (S n))),
        (Nat.leb_spec (Nat.max (S (charge a)) (budget_t t)) (S (S n)));try lia;reflexivity.
    + unfold proposal,admit. rewrite header. unfold test_a.
      rewrite (proj2 (Nat.leb_le _ _) le),h. reflexivity.
  - unfold proposal,admit. rewrite header. unfold test_a.
    rewrite (proj2 (Nat.leb_gt _ _) low).
    destruct (good a);[rewrite (proj2 (Nat.leb_gt (Nat.max (S (charge a)) (budget_t t)) f) ltac:(lia))|rewrite (proj2 (Nat.leb_gt _ _) low)];reflexivity.
Qed.

Theorem crossed a : good a = false ->
  forall t f, admit f env (proposal a t) =
    if S (charge a) <=? f then Reject TypeMismatch else Decline OutOfFuel.
Proof. intros h t f. rewrite admission. unfold need. rewrite h. reflexivity. Qed.

Print Assumptions infer_exact.
Print Assumptions header.
Print Assumptions first.
Print Assumptions sort.
Print Assumptions proposition.
Print Assumptions after_header.
Print Assumptions admission.
Print Assumptions crossed.
