(** The endpoint of an opaque extension can be sound even when the
    scanned eight-action history has no well-formed derivation. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LimitGate BodyChecks ShapeBase DLeafBase DLeafDecl DLeafExact
  MotiveDeclHistory.
From Joint Require MotiveDeclOpaque.

Definition candidate s t k c j b d :=
  entry s BodyChecks.fresh [] (statement t d) (DLeafBase.gate t k c j b) :: ds.

Theorem good_history s t k c j b d : s <> assumption ->
  (realizable (candidate s t k c j b d) <-> c = b /\ c = d).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold candidate.
  rewrite (history_iff state MotiveDeclOpaque.available (header_read t d) (term_read t k c j b) val).
  exact (exact_type formed state t k c j b d).
Qed.

Theorem good_certificate s t k c j b d : s <> assumption ->
  (certifiable (candidate s t k c j b d) <-> c = b /\ c = d).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold candidate.
  rewrite (certificate_iff state MotiveDeclOpaque.available (header_read t d) (term_read t k c j b) val).
  exact (exact_type formed state t k c j b d).
Qed.

Arguments good_history s t k c j b d _ : clear implicits.
Arguments good_certificate s t k c j b d _ : clear implicits.

Print Assumptions good_history.
Print Assumptions good_certificate.
