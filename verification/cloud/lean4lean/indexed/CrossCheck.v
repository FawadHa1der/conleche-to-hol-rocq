(** Raw, inferred and checked decisions for every fuel after the
    small block has been prepended to an arbitrary environment. *)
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
From Joint Require Import CrossInfer.
Section Test.
Context {ps:list name} {v:level} (h:check_level ps v = Accept tt)
    (tail:environment) (b i:bool).
Let env := block ++ tail.
Let g := here v.

Lemma type_decision n :
  defeq_method (checker (S n) env ps) g (output v b i) (output v b b) =
   if (if Bool.eqb b i then 1 else 5 + cost v) <=? S n then Accept (allowed v b i)
   else Decline OutOfFuel.
Proof.
  unfold allowed, env, g. destruct (Bool.eqb b i) eqn:q.
  - rewrite Bool.eqb_true_iff in q. rewrite q. apply defeq_alpha.
    destruct i; lazy -[level_eqb]; rewrite leq_refl; reflexivity.
  - assert (p:b=negb i) by (destruct b,i; try reflexivity; discriminate).
    exact (eq_ind (negb i) (fun j => defeq_method (checker (S n) (block ++ tail) ps)
      (here v) (output v b i) (output v b j) = _) (@decision ps v h tail (Some b) i (S n)) b (eq_sym p)).
Qed.

Theorem raw_exact n : raw tail ps n v b i =
  if threshold v b i <=? n then Accept (allowed v b i) else Decline OutOfFuel.
Proof.
  unfold threshold. destruct n as [|[|[|n]]]; try (destruct (Bool.eqb b i); reflexivity).
  - unfold raw,defeq. rewrite (eq_refl : core_supported (block ++ tail) (program v b i) = true).
    rewrite (eq_refl : core_supported (block ++ tail) (reduct b) = true). cbn [andb].
    rewrite head_step_eq. unfold defeq_step.
    set (r := inference_only (checker 1 (block ++ tail) ps)).
    assert (quick0 : core_quick r 1 (here v) (program v b i) (reduct b) = Accept None)
      by reflexivity.
    assert (failed : core_true_shortcut r (block ++ tail) (here v) (program v b i) (reduct b) = Accept false)
      by reflexivity.
    rewrite quick0, failed. cbn [Syntax.bind]. unfold r, core_proof_irrel.
    cbn [inference_only infer_method]. rewrite infer_only_step.
    cbv [program plug lhs DualOpen.ctor subst_levels subst_level lookup_level u map infer_step].
    rewrite name_eqb_refl. cbn [Syntax.bind]. rewrite (lookup_F tail h).
    destruct (Bool.eqb b i); reflexivity.
  - change (S (S (S n))) with (3+n). rewrite (@raw_step ps v h tail b i n).
    change (2+n) with (S (S n)). unfold env,g in *.
    pose proof (type_decision (S n)) as test. unfold env,g in test. rewrite test.
    destruct (Bool.eqb b i); reflexivity.
Qed.
Lemma public_type n :
  defeq (S n) env ps g (output v b i) (output v b b) =
   if (if Bool.eqb b i then 1 else 5 + cost v) <=? S n then Accept (allowed v b i)
   else Decline OutOfFuel.
Proof. exact (type_decision n). Qed.

Theorem check_exact n :
  compare tail ps n v b i = verdict tt n (threshold v b i) (allowed v b i).
Proof.
  destruct n as [|n]; [unfold verdict,threshold; destruct (Bool.eqb b i); reflexivity|].
  unfold compare,check_defeq. fold (call tail ps (S n) v b i). fold (raw tail ps (S n) v b i).
  rewrite (@infer_exact ps v h tail b i (S n)),raw_exact.
  assert (red : infer (S n) (block ++ tail) ps (here v) (reduct b) =
    Accept (output v b b)) by (destruct b; reflexivity).
  rewrite red. unfold threshold, verdict.
  pose proof (public_type n) as ty. unfold env,g in ty.
  destruct (Bool.eqb b i) eqn:d.
  - assert (ok : allowed v b i = true) by (unfold allowed; now rewrite d).
    rewrite ok in *. destruct n; [reflexivity|].
    cbn [Nat.leb Syntax.bind] in *. rewrite ty. destruct n; reflexivity.
  - destruct (6 + cost v <=? S n) eqn:enough; [|reflexivity].
    destruct (allowed v b i); [|reflexivity]. cbn [Syntax.bind]. rewrite ty.
    apply Nat.leb_le in enough. rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : 5 + cost v <= S n)).
    reflexivity.
Qed.
End Test.

Print Assumptions type_decision.
Print Assumptions raw_exact.
Print Assumptions public_type.
Print Assumptions check_exact.
