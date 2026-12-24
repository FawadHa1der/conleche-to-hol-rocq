(** Every reliable binder-comparison procedure preserves the
    fragment when used in the batch driver. In particular this covers
    the new procedure that resumes after exposing a binder. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream MixedLookup MixedPublic BodyChecks
  LazyCompare LazyInfer LazyAdmit LazyBatch ResumeCompare JointPublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Preparation.
Variable method : test.
Lemma one b k ds out input : allowed ds ->
  LazyBatch.one method b k ds input = Some out -> allowed out.
Proof.
  intros good h. destruct input as [n ps ty []|p n ps ty e []|n ps ty e|n ps ty e []|];
    try discriminate; cbn [LazyBatch.one] in h; unfold forecast in h;
    destruct (ready _ _ _ _ _ _ _ _ _) in h;try discriminate;
    injection h as <-;intros s [bad|old];try discriminate;exact (good s old).
Qed.

Lemma retain b k inputs ds out : allowed ds ->
  prepare method b k ds inputs = Some out -> allowed out.
Proof.
  revert ds. induction inputs as [|x xs ih];intros ds good ok.
  - now injection ok as <-.
  - cbn [prepare] in ok. destruct (LazyBatch.one _ _ _ _ _) eqn:h;[|discriminate].
    exact (ih _ (one good h) ok).
Qed.

Hypothesis reliable_method : reliable method.

Theorem install ds tr A b k inputs out :
  chunks ds -> certified ds tr A -> allowed ds -> prepare method b k ds inputs = Some out ->
  check_declarations (S (S k)) ds inputs = Accept out /\
  chunks out /\ exists more E, length more = length inputs /\
  certified out (more ++ tr) E /\ rebuild out = Some E /\ corresponds out E /\
  sound E /\ concludes out E.
Proof.
  intros formed state subset ok.
  destruct (LazyBatch.batch reliable_method formed state ok) as (go & form & more & E & len & hist & rb & rel & safe).
  split;[exact go|]. split;[exact form|]. exists more,E.
  exact (conj len (conj hist (conj rb (conj rel
    (conj safe (JointPublic.public form hist (retain subset ok))))))).
Qed.

End Preparation.

Corollary seven b k inputs out :
  prepare ResumeCompare.route b k ds inputs = Some out ->
  check_declarations (S (S k)) ds inputs = Accept out /\
  exists tr E, length tr = length inputs + 7 /\ certified out tr E /\
    rebuild out = Some E /\ corresponds out E /\ sound E /\ concludes out E.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & count & state & form & _).
  intro ok. destruct (install ResumeCompare.route_ok form state (with_direct state eq_refl) ok)
    as (go & _ & more & F & len & result).
  split;[exact go|]. exists (more ++ tr),F. now rewrite length_app,count,len.
Qed.

Print Assumptions one.
Print Assumptions retain.
Print Assumptions install.
Print Assumptions seven.
