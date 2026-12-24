(** A prediction is stable with more sweeps. This pass
    retains every successful prediction using syntax alone. *)
From Stdlib Require Import List Bool Lia.
From LeanPort Require Import Syntax Checker Primitives Declarations.
From Joint Require Import PrefixMatchAlias BodyCalc BodyAdmission BodyStream
  ConvertSweep ConvertGrade ConvertAdmission ConvertStream.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma fit_more k j ds ps ty t :
  k <= j -> fit k ds ps ty t = true -> fit j ds ps ty t = true.
Proof.
  intros le h. unfold fit in *. destruct (expr_eqb t ty); [reflexivity|].
  destruct (grade (meet k ds ps) ds ps [] ty) as [[]|] eqn:g; try discriminate.
  rewrite (lift_budget le g). exact (more le h).
Qed.

Lemma predict_more k j ds s n ps ty e next :
  k <= j -> predict k ds s n ps ty e = Some next ->
  predict j ds s n ps ty e = Some next.
Proof.
  intros le. unfold predict. destruct (primitive_lookup n); [discriminate|]. destruct s.
  { destruct (grade (meet k ds ps) ds ps [] ty) as [[]|] eqn:g; try discriminate.
    now rewrite (lift_budget le g). }
  all: destruct (grade (meet k ds ps) ds ps [] e) as [t|] eqn:g; [|discriminate];
    destruct (fit k ds ps ty t) eqn:h; [|discriminate];
    now rewrite (lift_budget le g), (fit_more le h).
Qed.

Lemma predict_first k ds s n ps ty e next :
  BodyAdmission.predict ds s n ps ty e = Some next ->
  predict k ds s n ps ty e = Some next.
Proof.
  unfold BodyAdmission.predict,predict. destruct (primitive_lookup n); [discriminate|]. destruct s.
  { destruct (grade expr_eqb ds ps [] ty) as [[]|] eqn:g; try discriminate.
    now rewrite (lift_syntax k g). }
  all: destruct (grade expr_eqb ds ps [] e) as [t|] eqn:g; [|discriminate];
    destruct (expr_eqb t ty) eqn:h; [|discriminate];
    unfold fit; now rewrite (lift_syntax k g),h.
Qed.

Lemma forecast_more k j ds input next :
  k <= j -> forecast k ds input = Some next -> forecast j ds input = Some next.
Proof.
  intro le. destruct input as [n ps ty []|h n ps ty e []|n ps ty e|n ps ty e []|];
    try discriminate; now apply predict_more.
Qed.

Lemma forecast_first k ds input next :
  BodyAdmission.forecast ds input = Some next -> forecast k ds input = Some next.
Proof.
  destruct input as [n ps ty []|h n ps ty e []|n ps ty e|n ps ty e []|];
    try discriminate; apply predict_first.
Qed.

Theorem stream_more k j ds actions next :
  k <= j -> preflight k ds actions = Some next -> preflight j ds actions = Some next.
Proof.
  intro le. revert ds. induction actions as [|[f n recs|n input] rest ih];intro ds;auto.
  - apply ih.
  - cbn [preflight propose].
    destruct (forecast k ds input) as [mid|] eqn:p; [|discriminate].
    rewrite (forecast_more le p). apply ih.
Qed.

Theorem stream_first k ds actions next :
  BodyStream.preflight ds actions = Some next -> preflight k ds actions = Some next.
Proof.
  revert ds. induction actions as [|[f n recs|n input] rest ih];intro ds;auto.
  - apply ih.
  - cbn [BodyStream.preflight BodyStream.propose preflight propose].
    destruct (BodyAdmission.forecast ds input) as [mid|] eqn:p; [|discriminate].
    rewrite (forecast_first k p). apply ih.
Qed.

Print Assumptions fit_more.
Print Assumptions predict_more.
Print Assumptions predict_first.
Print Assumptions forecast_more.
Print Assumptions forecast_first.
Print Assumptions stream_more.
Print Assumptions stream_first.
