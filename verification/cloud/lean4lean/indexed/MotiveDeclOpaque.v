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
From Joint Require Import LimitGate BodyChecks Motive MotiveDecl MotiveDeclExact
  MotiveDeclHistory.
From Joint Require MotiveRun.

Definition candidate s k c j b d :=
  entry s BodyChecks.fresh [] (statement d) (Motive.gate k c j b) :: ds.

Lemma available : find_decl BodyChecks.fresh ds = None.
Proof. reflexivity. Qed.

Theorem good_history s k c j b d : s <> assumption ->
  (realizable (candidate s k c j b d) <-> c = b /\ c = d).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold candidate.
  rewrite (history_iff state available (header_read d) (term_read k c j b) val).
  exact (exact_type formed state k c j b d).
Qed.

Theorem good_certificate s k c j b d : s <> assumption ->
  (certifiable (candidate s k c j b d) <-> c = b /\ c = d).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold candidate.
  rewrite (certificate_iff state available (header_read d) (term_read k c j b) val).
  exact (exact_type formed state k c j b d).
Qed.

Arguments good_history s k c j b d _ : clear implicits.
Arguments good_certificate s k c j b d _ : clear implicits.

Theorem all_rebuild s k c j b d :
  let out := candidate s k c j b d in
  chunks out /\ exists F, rebuild out = Some F /\ corresponds out F.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  split;[apply constant_ok;exact formed|].
  exact (structural state available (header_read d) (term_read k c j b) s).
Qed.

Lemma same d k c j b k' c' j' b' :
  let a := candidate opaque k c j b d in
  let z := candidate opaque k' c' j' b' d in
  rebuild a = rebuild z /\ rules a = rules z.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & _).
  exact (erase_opaque (n:=BodyChecks.fresh) state (header_read d)
    (term_read k c j b) (term_read k' c' j' b')).
Qed.

(** One F works simultaneously for every body, for either fixed d. *)
Theorem endpoint d :
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
  forall k c j b, let out := candidate opaque k c j b d in
    rebuild out = Some F /\ corresponds out F.
Proof.
  destruct (proj2 (good_certificate opaque 0 d 0 d d ltac:(discriminate))
    (conj eq_refl eq_refl)) as [tr [F state]].
  destruct (recover state) as [built [_ ok]].
  exists F. split;[exact (VEnvDeclsWF_to_VEnvWF (history state))|].
  split;[exact ok|].
  intros k c j b out. assert (eq : rebuild out = Some F).
  { unfold out. now rewrite (proj1 (same d k c j b 0 d 0 d)). }
  exact (conj eq (rebuild_exact eq)).
Qed.

(** Changing one written bit is enough. Even observing the complete
    weak-head trace of the body before installation does not repair the
    loss of evidence. The history reader itself still detects the edit. *)
Theorem mismatch k j d :
  let a := candidate opaque k d j d d in
  let z := candidate opaque k (negb d) j d d in
  map signature a = map signature z /\ rules a = rules z /\
  (forall f, whnf f ds [] empty_context (Motive.gate k d j d) =
             whnf f ds [] empty_context (Motive.gate k (negb d) j d)) /\
  scan a <> scan z /\ certifiable a /\ ~ realizable z /\
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
    rebuild a = Some F /\ rebuild z = Some F /\ corresponds a F /\ corresponds z F.
Proof.
  intros a z.
  assert (valid : certifiable a).
  { apply (proj2 (good_certificate opaque k d j d d ltac:(discriminate))). auto. }
  assert (invalid : ~realizable z).
  { intro h. destruct (proj1 (good_history opaque k (negb d) j d d ltac:(discriminate)) h)
      as [eq _]. destruct d;discriminate. }
  assert (diff : scan a <> scan z).
  { intro e. apply invalid. destruct (realize valid) as (tr & F & ok & hist).
    exists tr,F. now rewrite <-e. }
  split;[reflexivity|].
  split;[exact (proj2 (same d k d j d k (negb d) j d))|].
  split;[intro f;now rewrite !MotiveRun.public|].
  refine (conj diff (conj valid (conj invalid _))).
  destruct (endpoint d) as [F [wf [sound all]]].
  destruct (all k d j d) as [r t],(all k (negb d) j d) as [s u].
  exists F. exact (conj wf (conj sound (conj r (conj s (conj t u))))).
Qed.

Print Assumptions available.
Print Assumptions good_history.
Print Assumptions good_certificate.
Print Assumptions all_rebuild.
Print Assumptions same.
Print Assumptions endpoint.
Print Assumptions mismatch.
