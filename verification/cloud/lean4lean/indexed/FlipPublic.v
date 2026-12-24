(** Public equality accepts symmetrically at a fixed fuel. The entire
    result, including timeout, is symmetric on a common type. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

From Joint Require AtomEquality.
From Joint Require Import AtomPrice.
From Joint Require AtomRaw AtomTight AtomDecision.
From Joint Require Import FlipCost.

Section Labels.
Variable bit : nat -> bool.

Definition within f m n t u a :=
  S m <= f /\ S n <= f /\ AtomCompare.bill bit a a <= f /\ price bit t u a <= f.

Lemma given G t u m n a b f :
  analyze bit G t = (m,returns a) -> analyze bit G u = (n,returns b) ->
  (AtomEquality.test bit G t u f = Accept tt <->
   classify bit a = classify bit b /\ within f m n t u a).
Proof.
  intros l r. rewrite AtomDecision.public. unfold AtomDecision.forecast, AtomDecision.assess, within.
  rewrite l,r. cbn [fst snd]. destruct (AtomCompare.same bit a b) eqn:eq.
  - apply AtomCompare.agrees in eq.
    rewrite (@same_bill bit a b a a eq_refl (eq_sym eq)).
    cbn [fst snd].
    destruct (Nat.leb_spec (Nat.max (Nat.max (Nat.max (S m) (S n))
      (AtomCompare.bill bit a a)) (price bit t u a)) f).
    + split;intro;[repeat split;try assumption;lia|reflexivity].
    + split;[discriminate|intros [_ room];lia].
  - cbn [fst snd]. split.
    + destruct (Nat.max (Nat.max (S m) (S n)) (AtomCompare.bill bit a b) <=? f);discriminate.
    + intros [agree _]. apply AtomCompare.agrees in agree. congruence.
Qed.

Theorem extract G t u f :
  AtomEquality.test bit G t u f = Accept tt ->
  exists m n a b, analyze bit G t = (m,returns a) /\ analyze bit G u = (n,returns b) /\
     classify bit a=classify bit b /\ within f m n t u a.
Proof.
  intro ok.
  destruct (analyze bit G t) as [m [a|e]] eqn:l,(analyze bit G u) as [n [b|d]] eqn:r.
  { exists m,n,a,b. split;[reflexivity|]. split;[reflexivity|].
    now apply (@given G t u m n a b f l r). }
  all: rewrite AtomDecision.public in ok;unfold AtomDecision.forecast,AtomDecision.assess in ok;
    rewrite l,r in ok;cbn [fst snd] in ok;match type of ok with context [if ?c then _ else _] => destruct c;discriminate end.
Qed.

Theorem symmetric_reading G t u m n a b :
  analyze bit G t = (m,returns a) -> analyze bit G u = (n,returns b) ->
  classify bit a=classify bit b ->
  AtomDecision.forecast bit G t u = AtomDecision.forecast bit G u t.
Proof.
  intros l r eq. unfold AtomDecision.forecast,AtomDecision.assess.
  rewrite l,r. cbn [fst snd].
  rewrite (proj2 (AtomCompare.agrees bit a b) eq), (proj2 (AtomCompare.agrees bit b a) (eq_sym eq)).
  now rewrite (@same_bill bit a b b a eq (eq_sym eq)),(@retype bit t u a b eq),
    (reverse_price bit t u b),(Nat.max_comm (S m)).
Qed.

Theorem symmetric_on_success G t u f :
  AtomEquality.test bit G t u f = Accept tt ->
  forall k, AtomEquality.test bit G t u k=AtomEquality.test bit G u t k.
Proof.
  intro ok. destruct (@extract G t u f ok) as [m [n [a [b [l [r [eq _]]]]]]].
  intro k. rewrite !AtomDecision.public. now rewrite (@symmetric_reading G t u m n a b l r eq).
Qed.

Theorem symmetric G t u f :
  AtomEquality.test bit G t u f = Accept tt <-> AtomEquality.test bit G u t f = Accept tt.
Proof.
  split;intro ok.
  - now rewrite <-(@symmetric_on_success G t u f ok f).
  - now rewrite <-(@symmetric_on_success G u t f ok f).
Qed.

End Labels.

Print Assumptions given.
Print Assumptions extract.
Print Assumptions symmetric_reading.
Print Assumptions symmetric_on_success.
Print Assumptions symmetric.
