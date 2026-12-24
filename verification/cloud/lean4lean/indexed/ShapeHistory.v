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
From Joint Require Import LimitGate BodyChecks ShapeBase ShapeDecl ShapeDeclExact
  MotiveDeclHistory.
From Joint Require MotiveDeclOpaque.

Definition candidate s t k c j b d :=
  entry s BodyChecks.fresh [] (statement t d) (ShapeBase.gate t k c j b) :: ds.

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

Theorem all_rebuild s t k c j b d :
  let out := candidate s t k c j b d in
  chunks out /\ exists F, rebuild out = Some F /\ corresponds out F.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  split;[apply constant_ok;exact formed|].
  exact (structural state MotiveDeclOpaque.available (header_read t d) (term_read t k c j b) s).
Qed.

Lemma same t d k c j b k' c' j' b' :
  let a := candidate opaque t k c j b d in
  let z := candidate opaque t k' c' j' b' d in
  rebuild a = rebuild z /\ rules a = rules z.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & _).
  exact (erase_opaque (n:=BodyChecks.fresh) state (header_read t d)
    (term_read t k c j b) (term_read t k' c' j' b')).
Qed.

(** One F works simultaneously for every body, for each fixed t and d. *)
Theorem endpoint t d :
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
  forall k c j b, let out := candidate opaque t k c j b d in
    rebuild out = Some F /\ corresponds out F.
Proof.
  destruct (proj2 (good_certificate opaque t 0 d 0 d d ltac:(discriminate))
    (conj eq_refl eq_refl)) as [tr [F state]].
  destruct (recover state) as [built [_ ok]].
  exists F. split;[exact (VEnvDeclsWF_to_VEnvWF (history state))|].
  split;[exact ok|].
  intros k c j b out. assert (eq : rebuild out = Some F).
  { unfold out. now rewrite (proj1 (same t d k c j b 0 d 0 d)). }
  exact (conj eq (rebuild_exact eq)).
Qed.


Print Assumptions good_history.
Print Assumptions good_certificate.
Print Assumptions all_rebuild.
Print Assumptions same.
Print Assumptions endpoint.
