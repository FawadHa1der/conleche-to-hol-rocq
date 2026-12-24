(** A single sweep classifies every route, depth and number of
    wrappers from the binder trial. Fuel of the public checker is a
    separate question. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitDecl LimitGate PrefixMatch PrefixMatchAlias
  PrefixMatchStream PrefixMatchBridge BodyCalc BodyAdmission BodyStream BodyChecks
  BodyConvertedChecks ConvertSweep ConvertGrade ConvertAdmission ConvertStream
  ConvertMore BinderFuel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma chart_lift b bs e t : chart bs e = Some t ->
  grade (meet b env [alpha]) env [alpha] bs e = Some t.
Proof.
  apply extend_grade. intros x y h. apply direct. unfold core_alpha_eq in h.
  destruct (core_alpha 256 x y) as [[] rem] eqn:p;[|discriminate].
  exact (@core_alpha_sound x 256 y rem p).
Qed.

Lemma sweep_wrappers d j : sweep env [alpha] (wrappers j (alias d)) = pbody.
Proof.
  induction j; [destruct d;reflexivity|].
  cbn [wrappers wrap sweep]. rewrite IHj. reflexivity.
Qed.

Lemma sweep_ty k ok x :
  sweep env [alpha] (ty k ok x) = ty k ok (sweep env [alpha] x).
Proof.
  assert (a : sweep env [alpha] (products k x) = products k (sweep env [alpha] x)).
  { induction k; [reflexivity|]. cbn [products sweep]. now rewrite IHk. }
  unfold ty. cbn [sweep]. rewrite a. destruct ok;reflexivity.
Qed.

Lemma eq_ty k ok x y : expr_eqb (ty k ok x) (ty k ok y) = expr_eqb x y.
Proof.
  assert (a : expr_eqb (products k x) (products k y) = expr_eqb x y).
  { induction k; [reflexivity|]. cbn [products expr_eqb]. now rewrite IHk. }
  unfold ty. cbn [expr_eqb]. rewrite a. destruct ok;reflexivity.
Qed.

Lemma crossed b k :
  meet b env [alpha] (ty k false pbody) (inferred k false) = false.
Proof.
  unfold inferred. induction b;cbn [meet];rewrite eq_ty; [reflexivity|].
  rewrite !sweep_ty. exact IHb.
Qed.

Theorem classify d k j ok b :
  meet (S b) env [alpha] (header d k j ok) (inferred k ok) = ok.
Proof.
  unfold header,inferred. cbn [meet]. rewrite eq_ty,!sweep_ty,sweep_wrappers.
  destruct ok.
  - destruct (expr_eqb (wrappers j (alias d)) (domain true));[reflexivity|].
    apply direct. rewrite eq_ty. reflexivity.
  - assert (q : expr_eqb (wrappers j (alias d)) (domain false) = false)
      by (destruct d,j;reflexivity).
    rewrite q. apply crossed.
Qed.

Theorem decision d k j ok b :
  forecast (S b) env (example d k j ok) =
    if ok then Some (returned d k j ok) else None.
Proof.
  unfold example,forecast,predict. assert (p : primitive_lookup BodyChecks.fresh = None) by reflexivity. rewrite p.
  rewrite (chart_lift (S b) (term_grade k ok)). unfold fit.
  rewrite (chart_lift (S b) (header_grade d k j ok)),classify.
  destruct ok; [now rewrite orb_true_r|].
  unfold inferred,header. rewrite eq_ty. destruct d,j;reflexivity.
Qed.

Theorem positive d k j fuel :
  admit fuel env (example d k j true) = Accept (returned d k j true) ->
  exists tr E, length tr = 10 /\ certified (returned d k j true) tr E /\
    chunks (returned d k j true) /\ rebuild (returned d k j true) = Some E /\
    corresponds (returned d k j true) E /\ sound E.
Proof.
  intro h. destruct extended as [tr [A [len [state formed]]]].
  destruct (ConvertAdmission.plain_step formed state (decision d k j true 0) h)
    as [_ [step [E [done keep]]]].
  exists (step::tr), E. split; [cbn [length];now rewrite len|].
  exact (conj done (conj (keep formed) (recover done))).
Qed.

Print Assumptions chart_lift.
Print Assumptions sweep_wrappers.
Print Assumptions sweep_ty.
Print Assumptions eq_ty.
Print Assumptions crossed.
Print Assumptions classify.
Print Assumptions decision.
Print Assumptions positive.
