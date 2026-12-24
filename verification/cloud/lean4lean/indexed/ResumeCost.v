(** The outer beta wrappers are paid for in parallel with the guard
    before lazy reduction and with the original binder comparison. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations.
From Joint Require Import Singleton LimitGate PrefixMatchAlias CrossBase
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel BinderFuel BinderFuelBase
  BinderFuelPi BinderFuelResult ResumeDelay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma settle n g a b c :
  BinderFuelBase.last n g (node a b) (node a c) = cmp (S n) g (node a b) (node a c).
Proof.
  unfold cmp. rewrite head_step_eq. unfold defeq_step,BinderFuelBase.last.
  cbn [core_lazy_delta]. generalize (inference_only (checker n env [alpha])). intro rec.
  unfold core_quick. destruct (core_alpha_eq _ _);[reflexivity|].
  unfold node. destruct (defeq_method rec g a a) as [[|]| |];try reflexivity.
  destruct (defeq_method rec (push_binding g a None) b c);reflexivity.
Qed.

Theorem redex n g m d k j ok :
  cmp (S (S (S n))) g (inferred k ok) (goal m d k j ok) =
  if (k <=? n) && (m <=? n)
  then cmp (S (S (S n))) g (inferred k ok) (header d k j ok)
  else Decline OutOfFuel.
Proof.
  set (rec := inference_only (checker (S (S n)) env [alpha])).
  set (x := inferred k ok). set (y := goal m d k j ok).
  assert (q : core_quick rec (S (S n)) g x y = Accept None) by reflexivity.
  assert (t : core_true_shortcut rec env g x y = Accept false) by reflexivity.
  assert (w : whnf_core_method rec true g x = Accept x) by reflexivity.
  assert (p : core_proof_irrel rec (S (S n)) g x y =
      if k <=? n then Accept None else Decline OutOfFuel) by apply irrelevant.
  assert (h : whnf_core_method rec true g y =
      if m <=? n then Accept (header d k j ok) else Decline OutOfFuel)
    by (exact (ResumeDelay.expose (S (S n)) g (S m) d k j ok)).
  unfold cmp at 1. rewrite head_step_eq. unfold defeq_step. cbv zeta. fold rec.
  rewrite q. cbn [Syntax.bind]. rewrite t. cbn [Syntax.bind].
  rewrite p. destruct (k <=? n);[|reflexivity]. cbn [Syntax.bind].
  rewrite w. cbn [Syntax.bind]. rewrite h. destruct (m <=? n);[|reflexivity].
  exact (settle (S (S n)) g (domain ok) (products k (domain ok)) (products k (wrappers j (alias d)))).
Qed.

Definition cost m d k j ok := Nat.max (3 + Nat.max k m) (threshold d k j ok).

Theorem comparison f g m d k j ok :
  cmp f g (inferred k ok) (goal m d k j ok) =
  if cost m d k j ok <=? f then Accept ok else Decline OutOfFuel.
Proof.
  assert (minimum : 3 <= cost m d k j ok) by (unfold cost;lia).
  destruct f as [|[|[|n]]].
  - rewrite (proj2 (Nat.leb_gt (cost m d k j ok) 0) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.leb_gt (cost m d k j ok) 1) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.leb_gt (cost m d k j ok) 2) ltac:(lia)). destruct ok;reflexivity.
  - rewrite redex. unfold cost.
    destruct (Nat.leb_spec k n), (Nat.leb_spec m n);cbn [andb];
      try solve [rewrite (proj2 (Nat.leb_gt (Nat.max (3 + Nat.max k m) (threshold d k j ok)) (S (S (S n)))) ltac:(lia));reflexivity].
    destruct (easy d j ok) eqn:e.
    + destruct d,j,ok;try discriminate.
      change (header Direct k 0 true) with (inferred k true).
      rewrite reflexive_total. pose proof (proj2 (thresholds Direct k 0 true)).
      unfold threshold. rewrite e.
      destruct (Nat.leb_spec (reflexive_fee k) (S (S (S n)))),
        (Nat.leb_spec (Nat.max (3 + Nat.max k m) (Nat.max 2 (S k))) (S (S (S n))));try lia;reflexivity.
    + rewrite hard_total,charge_identity by exact e.
      destruct (Nat.leb_spec (S (k + fee d j ok)) (S (S (S n)))),
        (Nat.leb_spec (Nat.max (3 + Nat.max k m) (S (k + fee d j ok))) (S (S (S n))));try lia;reflexivity.
Qed.

Print Assumptions settle.
Print Assumptions redex.
Print Assumptions comparison.

Lemma grade m d k j ok bs :
  chart bs (delay m (header d k j ok)) = Some (ESort (level_of k)).
Proof.
  revert bs. unfold chart. induction m as [|m ih];intro bs.
  - cbn [delay header ty BodyCalc.grade].
    pose proof (product_grade d j k (Build_binding (domain ok) None :: bs)) as h.
    unfold chart in h. rewrite h. unfold exposed. rewrite tower_ok. destruct ok;reflexivity.
  - cbn [delay hold BodyCalc.grade]. rewrite ih. reflexivity.
Qed.

Lemma ready f m d k j ok :
  infer (S (S f)) env [alpha] empty_context (goal m d k j ok) = Accept (ESort (level_of k)).
Proof. exact (@BodyCalc.fast f env [alpha] _ empty_context _ (grade (S m) d k j ok [])). Qed.

Lemma sort f m d k j ok :
  sort_of (checker (S (S f)) env [alpha]) empty_context (goal m d k j ok) = Accept (level_of k).
Proof.
  unfold sort_of. pose proof (ready f m d k j ok) as run. unfold infer in run.
  rewrite run. cbn [Syntax.bind]. now rewrite whnf_sort by apply level.
Qed.

Lemma prefix f m d k j ok :
  check_header (S (S f)) env BodyChecks.fresh [alpha] (goal m d k j ok) = Accept tt.
Proof.
  unfold check_header. unfold goal at 1. rewrite scope,ready.
  cbn [Syntax.bind]. unfold whnf. now rewrite whnf_sort by apply level.
Qed.

Lemma proposition f m d k j ok :
  check_proposition (S (S f)) env [alpha] (goal m d k j ok) =
    if S k <=? S (S f) then Accept tt else Decline OutOfFuel.
Proof.
  rewrite <- (BinderFuel.proposition f d k j ok).
  unfold check_proposition. rewrite ready.
  rewrite (@BodyCalc.fast f env [alpha] (header d k j ok) empty_context _ (header_grade d k j ok)).
  reflexivity.
Qed.

Theorem admission f m d k j ok :
  admit f env (claim m d k j ok) =
  if cost m d k j ok <=? f then
    if ok then Accept (output m d k j ok) else Reject TypeMismatch
  else Decline OutOfFuel.
Proof.
  assert (low : 3 <= cost m d k j ok /\ S k <= cost m d k j ok) by (unfold cost;lia).
  destruct f as [|[|f]].
  - rewrite (proj2 (Nat.leb_gt (cost m d k j ok) 0) ltac:(lia)).
    unfold claim,admit,check_header,goal. rewrite scope. reflexivity.
  - rewrite (proj2 (Nat.leb_gt (cost m d k j ok) 1) ltac:(lia)).
    unfold claim,admit,check_header,goal. rewrite scope. reflexivity.
  - unfold claim,admit. rewrite prefix,proposition. unfold checked_constant.
    rewrite prefix,term_scope. unfold check. rewrite sort.
    rewrite (@BodyCalc.fast f env [alpha] (term k ok) empty_context _ (term_grade k ok)).
    cbn [Syntax.bind]. unfold defeq.
    assert (x : core_supported env (inferred k ok) = true)
      by (apply ty_supported;destruct ok;reflexivity).
    assert (y : core_supported env (goal m d k j ok) = true) by apply support.
    rewrite x,y. cbn [andb].
    pose proof (comparison (S (S f)) empty_context m d k j ok) as eq. unfold cmp in eq. rewrite eq.
    destruct (Nat.leb_spec (S k) (S (S f))), (Nat.leb_spec (cost m d k j ok) (S (S f)));
      try lia;destruct ok;reflexivity.
Qed.

Print Assumptions grade.
Print Assumptions ready.
Print Assumptions sort.
Print Assumptions prefix.
Print Assumptions proposition.
Print Assumptions admission.
