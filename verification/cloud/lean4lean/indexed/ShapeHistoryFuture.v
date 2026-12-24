(** Arbitrary independently readable continuations of an opaque header.
    Classification keeps the exact final semantic environment fixed. *)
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
From Joint Require Import ShapeHistory.
From Joint Require ShapeRun MotiveDeclFuture.

(** Changing one written bit is enough. Even observing the complete
    weak-head trace of the body before installation does not repair the
    loss of evidence. The history reader itself still detects the edit. *)
Theorem mismatch x k j d :
  let a := candidate opaque x k d j d d in
  let z := candidate opaque x k (negb d) j d d in
  map signature a = map signature z /\ rules a = rules z /\
  (forall ps g f, whnf f ds ps g (ShapeBase.gate x k d j d) =
             whnf f ds ps g (ShapeBase.gate x k (negb d) j d)) /\
  scan a <> scan z /\ certifiable a /\ ~ realizable z /\
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
    rebuild a = Some F /\ rebuild z = Some F /\ corresponds a F /\ corresponds z F.
Proof.
  intros a z.
  assert (valid : certifiable a).
  { apply (proj2 (good_certificate opaque x k d j d d ltac:(discriminate))). auto. }
  assert (invalid : ~realizable z).
  { intro h. destruct (proj1 (good_history opaque x k (negb d) j d d ltac:(discriminate)) h)
      as [eq _]. destruct d;discriminate. }
  assert (diff : scan a <> scan z).
  { intro e. apply invalid. destruct (realize valid) as (tr & F & ok & hist).
    exists tr,F. now rewrite <-e. }
  split;[reflexivity|].
  split;[exact (proj2 (same x d k d j d k (negb d) j d))|].
  split;[intros ps g f;now rewrite !ShapeRun.ambient|].
  refine (conj diff (conj valid (conj invalid _))).
  destruct (endpoint x d) as [F [wf [sound all]]].
  destruct (all k d j d) as [r t],(all k (negb d) j d) as [s u].
  exists F. exact (conj wf (conj sound (conj r (conj s (conj t u))))).
Qed.

Definition after p x k c j b d := p ++ candidate opaque x k c j b d.

Theorem indistinguishable p t x d k c j b k' c' j' b' :
  scan p = Some t ->
  let a := after p x k c j b d in let z := after p x k' c' j' b' d in
  map signature a = map signature z /\ rebuild a = rebuild z /\ rules a = rules z.
Proof.
  intros ok a z. split.
  - unfold a,z,after. now rewrite !map_app.
  - destruct (same x d k c j b k' c' j' b') as [r e].
    exact (MotiveDeclFuture.observers ok r e).
Qed.

Definition reaches env F := exists tr, certified env tr F.

Theorem classify_at p t x k c j b d F :
  scan p = Some t ->
  (reaches (after p x k c j b d) F <->
    (c = b /\ c = d) /\ reaches (after p x 0 d 0 d d) F).
Proof.
  intro ok. pose proof (proj1 (same x d k c j b 0 d 0 d)) as eq.
  split.
  - intros [tr full]. split.
    + apply (proj1 (good_history opaque x k c j b d ltac:(discriminate))).
      apply (MotiveDeclFuture.no_repair ok),realize. now exists tr,F.
    + assert (real : realizable (candidate opaque x 0 d 0 d d)).
      { apply (proj2 (good_history opaque x 0 d 0 d d ltac:(discriminate))). auto. }
      exact (MotiveDeclFuture.transport ok eq full real).
  - intros [aligned [tr full]].
    pose proof (proj2 (good_history opaque x k c j b d ltac:(discriminate)) aligned) as real.
    exact (MotiveDeclFuture.transport ok (eq_sym eq) full real).
Qed.

Lemma project env : certifiable env <-> exists F, reaches env F.
Proof.
  split;intros [a [b ok]];now exists b,a.
Qed.

Theorem classify p t x k c j b d :
  scan p = Some t ->
  (certifiable (after p x k c j b d) <->
    (c = b /\ c = d) /\ certifiable (after p x 0 d 0 d d)).
Proof.
  intro ok. rewrite !project. split.
  - intros [F cert]. apply (classify_at x k c j b d F ok) in cert as [eq good].
    split;[exact eq|now exists F].
  - intros [eq [F cert]]. exists F. apply (classify_at x k c j b d F ok). auto.
Qed.

Theorem persists p t x k j d :
  scan p = Some t ->
  let a := after p x k d j d d in let z := after p x k (negb d) j d d in
  certifiable a ->
  scan a <> scan z /\ ~ realizable z /\ exists F, VEnvWF F /\ SingletonBridge.sound F /\
    rebuild a = Some F /\ rebuild z = Some F /\ corresponds a F /\ corresponds z F.
Proof.
  intros ok a z [tr [F cert]].
  assert (bad : ~ realizable z).
  { intro old.
    destruct (mismatch x k j d) as (_ & _ & _ & _ & _ & no & _).
    exact (no (MotiveDeclFuture.no_repair ok old)). }
  split.
  - intro eq. apply bad. exists tr,F. rewrite <-eq. exact (conj (parsed cert) (history cert)).
  - split;[exact bad|]. destruct (recover cert) as [r [corr sound]].
    assert (other : rebuild z = Some F).
    { unfold z. rewrite <-(proj1 (proj2 (indistinguishable x d k d j d k (negb d) j d ok))).
      exact r. }
    exists F. exact (conj (VEnvDeclsWF_to_VEnvWF (history cert)) (conj sound
      (conj r (conj other (conj corr (rebuild_exact other)))))).
Qed.

Print Assumptions mismatch.
Print Assumptions indistinguishable.
Print Assumptions classify_at.
Print Assumptions project.
Print Assumptions classify.
Print Assumptions persists.
