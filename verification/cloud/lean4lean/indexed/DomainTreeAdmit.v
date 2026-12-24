(** The universe guard follows only the right spine. Conversion
    visits a prefix in left-to-right order, with independent fuel
    for the branches of each product. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree DomainTreeGrade.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint spine t :=
  match t with
  | Tip a => 3 + width a
  | Fork _ r => S (spine r)
  end.
Definition total t := Nat.max (spine t) (S (fee t)).

Lemma guard_cost t : forall k, right_cost (universe t) k = spine t.
Proof.
  induction t;intro k.
  - cbn [universe inner level_of right_cost]. rewrite ZeroFuel.guard_cost. reflexivity.
  - cbn [universe right_cost]. rewrite IHt2. reflexivity.
Qed.

Lemma guard_zero t : zero (universe t) = true.
Proof. induction t;[apply ZeroFuel.guard_zero|exact IHt2]. Qed.

Lemma guard_meta t : level_has_meta (universe t) = false.
Proof.
  induction t;[apply ZeroFuel.guard_meta|].
  cbn [universe level_has_meta]. now rewrite IHt1,IHt2.
Qed.

Theorem guard f t :
  quick f (top t) = if spine t <=? f then Accept true else Decline OutOfFuel.
Proof.
  unfold quick,budget,top. cbn [level_has_meta ZeroFuel.cost zero].
  rewrite guard_meta,guard_cost,guard_zero. reflexivity.
Qed.

Lemma covered t : agrees t = true -> spine t <= fee t.
Proof.
  induction t as [a|l hl r hr];cbn [agrees spine fee];intro h.
  - pose proof (minimum a). lia.
  - apply andb_true_iff in h as [x y]. rewrite x. specialize (hr y). lia.
Qed.

Theorem positive t : agrees t = true -> total t = S (fee t).
Proof. intro h. unfold total. pose proof (covered h). lia. Qed.

Lemma ready n t :
  infer (S (S n)) env [alpha] empty_context (allP dst t) = Accept (ESort (top t)).
Proof. exact (@BodyCalc.fast n env [alpha] _ empty_context _ (header_grade t)). Qed.

Lemma sort n t :
  sort_of (checker (S (S n)) env [alpha]) empty_context (allP dst t) = Accept (top t).
Proof.
  unfold sort_of. pose proof (ready n t) as run. unfold infer in run.
  rewrite run. cbn [Syntax.bind]. now rewrite whnf_sort by apply top_valid.
Qed.

Lemma prefix n t :
  check_header (S (S n)) env BodyChecks.fresh [alpha] (allP dst t) = Accept tt.
Proof.
  unfold check_header. rewrite scoped_header,ready.
  cbn [Syntax.bind]. unfold whnf. now rewrite whnf_sort by apply top_valid.
Qed.

Lemma proposition n t :
  check_proposition (S (S n)) env [alpha] (allP dst t) =
    if spine t <=? S (S n) then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition. rewrite ready. cbn [Syntax.bind]. unfold whnf.
  rewrite whnf_sort by apply top_valid.
  change ((z <- level_equiv (S (S n)) (top t) LZero ;;
    if z then Accept tt else Reject MalformedDeclaration) =
    if spine t <=? S (S n) then Accept tt else Decline OutOfFuel).
  rewrite ZeroFuel.exact,guard. destruct (spine t <=? S (S n));reflexivity.
Qed.

Theorem admission f t :
  admit f env (claim t) =
    if total t <=? f then
      if agrees t then Accept (output t) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  assert (low : 5 <= total t) by (unfold total;pose proof (lower t);lia).
  destruct f as [|[|n]].
  - rewrite (proj2 (Nat.leb_gt (total t) 0) ltac:(lia)).
    unfold claim,admit,check_header. rewrite scoped_header. reflexivity.
  - rewrite (proj2 (Nat.leb_gt (total t) 1) ltac:(lia)).
    unfold claim,admit,check_header. rewrite scoped_header. reflexivity.
  - unfold claim,admit. rewrite prefix,proposition. unfold checked_constant.
    rewrite prefix,scoped_term. unfold check. rewrite sort.
    rewrite (@BodyCalc.fast n env [alpha] (proof_term t) empty_context _ (term_grade t)).
    cbn [Syntax.bind]. unfold defeq.
    rewrite (@supported src t (or_introl eq_refl)),(@supported dst t (or_intror eq_refl)). cbn [andb].
    pose proof (comparison (S (S n)) empty_context t) as eq. unfold cmp in eq.
    rewrite eq. unfold total.
    destruct (Nat.leb_spec (spine t) (S (S n))), (Nat.leb_spec (S (fee t)) (S (S n))),
      (Nat.leb_spec (Nat.max (spine t) (S (fee t))) (S (S n)));try lia;
      destruct (agrees t);reflexivity.
Qed.

Print Assumptions guard_cost.
Print Assumptions guard_zero.
Print Assumptions guard_meta.
Print Assumptions guard.
Print Assumptions covered.
Print Assumptions positive.
Print Assumptions ready.
Print Assumptions sort.
Print Assumptions prefix.
Print Assumptions proposition.
Print Assumptions admission.
