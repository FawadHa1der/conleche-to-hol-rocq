(** Exact fuel and verdict for public inference. Raw equality uses the same result-type comparison one level down. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive SemanticModel
  UniverseSoundness DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader DualChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import CrossBase.
From Joint Require Import CrossSelector CrossCall.
From Joint Require Import CrossView CrossLevel.
Lemma view_low ps v (h:check_level ps v = Accept tt) tail k i n :
  n < 6 -> crossed tail ps n v k i = Decline OutOfFuel.
Proof.
  pose proof (leq_refl v) as e.
  destruct n as [|[|[|n]]]; intro lt; [reflexivity| | |].
  - unfold crossed. rewrite head_step_eq. unfold defeq_step. rewrite (quick e).
    destruct k; reflexivity.
  - unfold crossed. rewrite head_step_eq. unfold defeq_step. rewrite (quick e).
    destruct k; [reflexivity|]. cbn [Syntax.bind].
    assert (shortcut : core_true_shortcut (inference_only (checker 1 (block ++ tail) ps))
      (block ++ tail) (here v) (view v None i) (view v None (negb i)) = Accept false)
      by reflexivity.
    rewrite shortcut. cbn [Syntax.bind]. unfold core_proof_irrel. cbn [infer_method inference_only].
    rewrite infer_only_step. cbn [view fibre infer_step]. rewrite (lookup_B tail h). reflexivity.
  - change (S (S (S n))) with (3+n). rewrite (@view_step ps v h e tail k i n).
    unfold selector. destruct n as [|[|[|n]]]; [| | |lia]; cbn [Nat.add].
    all: repeat (apply lam_compare; [destruct i; lazy -[level_eqb]; try rewrite e; reflexivity
      |lazy -[level_eqb]; try rewrite e; reflexivity|]).
    all: rewrite head_step_eq; unfold defeq_step, core_quick;
      destruct i; cbn [arm negb core_alpha_eq core_alpha fst Nat.eqb]; reflexivity.
Qed.

Definition verdict {A} (x:A) n t (ok:bool) : result A :=
  if t <=? n then if ok then Accept x else Reject TypeMismatch else Decline OutOfFuel.
Definition threshold v b i := if Bool.eqb b i then 3 else 6 + cost v.
Definition allowed v b i := Bool.eqb b i || zero v.

Lemma decision ps v (h:check_level ps v = Accept tt) tail k i n :
  crossed tail ps n v k i =
  if 5 + cost v <=? n then Accept (zero v) else Decline OutOfFuel.
Proof.
  destruct (cost_exact (no_meta h)) as [p [_ cmp]].
  destruct (le_lt_dec 6 n) as [hi|lo].
  - replace n with (6 + (n-6)) by lia. rewrite (@view_high ps v h (leq_refl v)),cmp.
    reflexivity.
  - rewrite (@view_low ps v h tail k i n lo).
    rewrite (proj2 (Nat.leb_gt _ _) (ltac:(lia) : n < 5 + cost v)). reflexivity.
Qed.
Lemma family_decision ps v (h:check_level ps v = Accept tt) tail b i n :
  test_family tail ps (S n) v b i =
  if (if Bool.eqb b i then 1 else 5 + cost v) <=? S n then Accept (allowed v b i) else Decline OutOfFuel.
Proof.
  unfold allowed. destruct (Bool.eqb b i) eqn:q.
  - rewrite Bool.eqb_true_iff in q. subst. apply defeq_alpha. lazy -[level_eqb].
    rewrite leq_refl. destruct i; reflexivity.
  - replace b with (negb i) by (destruct b,i; try reflexivity; discriminate).
    exact (@decision ps v h tail None i (S n)).
Qed.
Theorem infer_exact ps v (h:check_level ps v = Accept tt) tail b i n :
  call tail ps n v b i = verdict (output v b i) n
    (if Bool.eqb b i then 2 else 6 + cost v) (allowed v b i).
Proof.
  destruct n as [|[|n]].
  - unfold verdict. destruct (Bool.eqb b i); reflexivity.
  - unfold call. rewrite infer_step_eq. cbv [program plug lhs DualOpen.ctor subst_levels subst_level lookup_level
      u map infer_step]. rewrite name_eqb_refl. cbn [Syntax.bind]. rewrite (lookup_F tail h).
    unfold verdict. destruct (Bool.eqb b i); reflexivity.
  - rewrite (call_step _ _ _ _ h (leq_refl v)), (family_decision h).
    unfold verdict. destruct (Bool.eqb b i); [destruct (allowed v b i); reflexivity|].
    change (6 + cost v <=? S (S n)) with (5 + cost v <=? S n).
    destruct (5 + cost v <=? S n), (allowed v b i); reflexivity.
Qed.
Lemma infer_out ps v (h:check_level ps v = Accept tt) tail b i n :
  infer_type_method (checker (2+n) (block ++ tail) ps) (here v) (program v b i) =
    Accept (output v b i).
Proof.
  change (2+n) with (S (S n)). rewrite infer_only_step.
  cbv [program plug lhs index arm selector DualOpen.ctor subst_levels subst_level lookup_level
    u map infer_step]. rewrite name_eqb_refl. cbn [Syntax.bind]. rewrite (lookup_F tail h).
  destruct i; reflexivity.
Qed.
Lemma raw_step ps v (h:check_level ps v = Accept tt) tail b i n :
  raw tail ps (3+n) v b i =
    defeq_method (checker (2+n) (block ++ tail) ps) (here v) (output v b i) (output v b b).
Proof.
  unfold raw. change (3+n) with (S (2+n)).
  unfold defeq. rewrite (eq_refl : core_supported (block ++ tail) (program v b i) = true).
  rewrite (eq_refl : core_supported (block ++ tail) (reduct b) = true). cbn [andb].
  rewrite head_step_eq. unfold defeq_step.
  set (r := inference_only (checker (2+n) (block ++ tail) ps)).
  assert (quick0 : core_quick r (2+n) (here v) (program v b i) (reduct b) = Accept None)
    by reflexivity.
  assert (failed : core_true_shortcut r (block ++ tail) (here v) (program v b i) (reduct b) = Accept false)
    by reflexivity.
  rewrite quick0, failed. cbn [Syntax.bind]. unfold r, core_proof_irrel,sort_of.
  cbn [inference_only infer_method whnf_method defeq_method].
  rewrite (infer_out h). cbn [Syntax.bind].
  pose proof (@infer_view ps v h tail (Some b) i n) as inv. cbn [view] in inv. rewrite inv.
  assert (yes : whnf_method (checker (2+n) (block ++ tail) ps) (here v) (ESort LZero) = Accept (ESort LZero)) by reflexivity.
  assert (eq : level_equiv (2+n) LZero LZero = Accept true) by reflexivity.
  assert (out : infer_type_method (checker (2+n) (block ++ tail) ps) (here v) (reduct b) =
    Accept (output v b b)) by (destruct b; reflexivity).
  cbn [Syntax.bind]. rewrite yes. cbn [Syntax.bind]. rewrite eq. cbn [Syntax.bind]. rewrite out.
  cbn [Syntax.bind].
  lazymatch goal with |- _ = ?t => destruct t; reflexivity end.
Qed.

Print Assumptions view_low.
Print Assumptions decision.
Print Assumptions family_decision.
Print Assumptions infer_exact.
Print Assumptions infer_out.
Print Assumptions raw_step.
