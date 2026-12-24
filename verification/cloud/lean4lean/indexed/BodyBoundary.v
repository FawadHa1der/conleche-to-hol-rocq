(** An exact stabilization result and two limits of the bare-constant
    comparison. A successful replay of raw metadata can contain cycles.
    A successful admission can need beta after the alias pass stops. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton LimitGate PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream BodyAdmission BodyChecks
  BodyOrder BodyConversion BodyConvertedChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma add_steps k j ds ps e :
  walk (k+j) ds ps e = walk j ds ps (walk k ds ps e).
Proof.
  revert e. induction k as [|k ih]; intro e; [reflexivity|].
  cbn [Nat.add walk]. destruct (advance ds ps e) eqn:q; [apply ih|].
  destruct j; [reflexivity|]. cbn [walk]. now rewrite q.
Qed.

Theorem stable ds tr A ps e k : chunks ds -> certified ds tr A ->
  length ds <= k -> walk k ds ps e = walk (length ds) ds ps e.
Proof.
  intros formed state large. replace k with (length ds + (k-length ds)) by lia.
  rewrite add_steps. destruct (k-length ds); [reflexivity|].
  cbn [walk]. now rewrite (endpoint ps e formed state).
Qed.

Definition self := EConst n3 [].
Definition cyclic := [entry (definition HintAbbrev) n3 [] prop self].

Theorem cycle :
  chunks cyclic /\
  (exists E, rebuild cyclic = Some E /\ corresponds cyclic E) /\
  advance cyclic [] self = Some self /\
  (forall k, walk k cyclic [] self = self) /\
  ~ (exists tr A, certified cyclic tr A) /\
  forecast [] (declare n3 [] prop self) = None /\
  (forall k, admit (S k) [] (declare n3 [] prop self) = Reject UnknownConstant).
Proof.
  assert (formed : chunks cyclic) by (apply constant_ok; apply nil_ok).
  split; [exact formed|]. split.
  - eexists. split; [reflexivity|]. now apply rebuild_exact.
  - split; [reflexivity|]. split.
    + induction k; [reflexivity|exact IHk].
    + split.
      * intros [tr [A cert]].
        exact (Nat.lt_irrefl _ (@drops cyclic tr A [] self self formed cert eq_refl)).
      * split; [reflexivity|intro;reflexivity].
Qed.

Definition beta_claim := InputTheorem BodyChecks.fresh [alpha] (wrap pbody) arg.
Theorem beta_gap :
  convert env [alpha] pbody (wrap pbody) = false /\
  admit 4 env beta_claim =
    Accept (entry theorem BodyChecks.fresh [alpha] (wrap pbody) arg :: env).
Proof. split; reflexivity. Qed.

Print Assumptions add_steps.
Print Assumptions stable.
Print Assumptions cycle.
Print Assumptions beta_gap.
