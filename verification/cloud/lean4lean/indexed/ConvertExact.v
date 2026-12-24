(** Exact prediction for this parameterized stream from the empty
    environment. This eliminates the admission premise for this family. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge
  PrefixMatchStream BodyStream BodyChecks BodyConvertedChecks
  BinderFuel BinderFuelResult BinderFuelHistory ConvertAdmission ConvertStream ConvertFamily.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem prediction d k j ok n b :
  preflight (S b) [] (trial d k j ok n) =
    if ok then Some (returned d k j ok) else None.
Proof.
  change (match forecast (S b) env (example d k j ok) with
          | Some ds => Some ds | None => None end =
    if ok then Some (returned d k j ok) else None).
  rewrite decision. destruct ok;reflexivity.
Qed.

Theorem public d k j ok f :
  process [] (trial d k j ok f) =
    if threshold d k j ok <=? f then verdict d k j ok else Decline OutOfFuel.
Proof.
  rewrite full_run. apply admission.
Qed.

Theorem exact_at d k j ok b f out :
  process [] (trial d k j ok f) = Accept out <->
    preflight (S b) [] (trial d k j ok f) = Some out /\ threshold d k j ok <= f.
Proof.
  rewrite public,prediction. unfold verdict.
  destruct (Nat.leb_spec (threshold d k j ok) f),ok;split;try discriminate;
    try (intros [h l]; try discriminate; try lia; now injection h as <-).
  intro h. injection h as <-. auto.
Qed.

Theorem realizable d k j ok b n out :
  preflight (S b) [] (trial d k j ok n) = Some out <->
    exists f, process [] (trial d k j ok f) = Accept out.
Proof.
  split.
  - intro h. exists (threshold d k j ok). apply (exact_at d k j ok b).
    rewrite prediction in *. auto.
  - intros [f h]. apply (exact_at d k j ok b) in h. rewrite prediction in *. tauto.
Qed.

Theorem ten_steps d k j :
  let ds := returned d k j true in
  process [] (trial d k j true (threshold d k j true)) = Accept ds /\
  exists tr E, length tr = 10 /\ certified ds tr E /\ chunks ds /\
    rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  cbv zeta. split.
  - rewrite public,Nat.leb_refl. reflexivity.
  - apply (positive (fuel:=threshold d k j true)).
    rewrite admission,Nat.leb_refl. reflexivity.
Qed.

Print Assumptions prediction.
Print Assumptions public.
Print Assumptions exact_at.
Print Assumptions realizable.
Print Assumptions ten_steps.
