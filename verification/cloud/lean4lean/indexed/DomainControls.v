(** Explicit counterexamples to domain-only acceptance, charging
    both conversions unconditionally, and ignoring the guard. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition left := Try 0 ViaP 0 0 true.
Definition crossed := Try 0 ViaP 0 0 false.
Definition deep k ok := Try (4 + k) ViaP 0 0 ok.
Definition wide k := Try 0 ViaP (6 + k) 0 true.

Lemma deep_cost k ok : charge (deep k ok) = 7 + k.
Proof.
  change (Nat.max (3 + Nat.max 0 (4 + k)) (threshold ViaP 0 0 ok) = 7 + k).
  destruct ok;[change (Nat.max (7 + k) 4 = 7 + k)|change (Nat.max (7 + k) 7 = 7 + k)];lia.
Qed.

(** Up to and including the domain comparison, changing only the
    body selector leaves the positive prediction unchanged. *)
Theorem mismatch k g :
  probe (8 + k) (push_binding g prop None) (under 0 (src left)) (under 0 (dst left)) = true /\
  probe (10 + k) g (actual left (deep k false)) (wanted left (deep k false)) = false /\
  admit (9 + k) env (proposal left (deep k false)) = Decline OutOfFuel /\
  admit (10 + k) env (proposal left (deep k false)) = Reject TypeMismatch /\
  admit (10 + k) env (proposal left (deep k true)) = Accept (result_env left (deep k true)).
Proof.
  assert (t : forall ok, total left (deep k ok) = 10 + k).
  { intro ok. rewrite domain_pass,deep_cost by reflexivity. change (3 + Nat.max 4 (7 + k) = 10 + k). lia. }
  split.
  - apply under_ok;[reflexivity|]. change (4 <= 7 + k). lia.
  - split.
    + destruct (probe _ _ _ _) eqn:e;[|reflexivity]. apply pair_exact in e as [_ [h _]]. discriminate.
    + rewrite !admission,!t,Nat.leb_refl,(proj2 (Nat.leb_gt (10 + k) (9 + k)) ltac:(lia)).
      auto.
Qed.

(** A crossed domain skips an arbitrarily expensive delayed body.
    The public declaration still reads the right spine of universes. *)
Theorem guard_gap k :
  need crossed (deep k true) = 10 /\
  need crossed (wide k) = 10 /\
  total crossed (deep k true) = 10 /\
  total crossed (wide k) = 10 + k /\
  cmp 10 empty_context (actual crossed (wide k)) (wanted crossed (wide k)) = Accept false /\
  admit 10 env (proposal crossed (deep k true)) = Reject TypeMismatch /\
  admit (9 + k) env (proposal crossed (wide k)) = Decline OutOfFuel /\
  admit (10 + k) env (proposal crossed (wide k)) = Reject TypeMismatch.
Proof.
  assert (w : total crossed (wide k) = 10 + k).
  { rewrite domain_fail by reflexivity. change (Nat.max (10 + k) 10 = 10 + k). lia. }
  rewrite comparison_pair,!admission,w,!Nat.leb_refl,(proj2 (Nat.leb_gt (10 + k) (9 + k)) ltac:(lia)).
  repeat split;reflexivity.
Qed.

Print Assumptions deep_cost.
Print Assumptions mismatch.
Print Assumptions guard_gap.
