(** Diagonal testing in either policy, in any linking environment.
    A restart may itself be universal. It erases the input, so the
    classifier question is trivial even if its halting is unknown. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

From Joint Require PolicyTrace.

Section Diagonal.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:Syntax.context)
  (p:nat->expr) (colour:tm unit -> tm Arrows.tree) (i:frame) (w:list frame).
Hypotheses (valid:Forall (known env) (i::w)) (erase:forall t,forget (colour t)=t).

Definition succeeds t :=
  exists y,returns mode env ps g (i::w) (emit p (colour t)) y.

Lemma observes t : Arrows.scoped 0 t ->
  (succeeds t <-> within mode (i::w) /\ PolicyTrace.observes (target (i::w)) t).
Proof.
  intro sc. assert (sc':Arrows.scoped 0 (colour t)).
  { apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)). change (Arrows.scoped 0 (forget (colour t))). now rewrite (erase t). }
  unfold succeeds. rewrite (@PolicyTrace.halts mode env ps g 0 p _ i w ltac:(intros j lt;lia)
    sc' valid),(erase t). reflexivity.
Qed.

Definition answers d := forall t, Arrows.scoped 0 t ->
  forall a c, Arrows.scoped 0 a -> Arrows.scoped 0 c ->
    (succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test d (Scott.code t) a c) <-> succeeds a)) /\
    (~succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test d (Scott.code t) a c) <-> succeeds c)).

Lemma no_classifier d : Arrows.scoped 0 d -> within mode (i::w) -> target (i::w)=input -> ~answers d.
Proof.
  intros hd high alive h. apply (Scott.no_decider hd).
  intros t ht a c ha hc. specialize (h t ht a c ha hc).
  pose proof (Scott.code_closed t) as code.
  assert (s : Arrows.scoped 0 (Scott.test d (Scott.code t) a c))
    by exact (conj (conj (conj hd code) ha) hc).
  rewrite (observes (t:=app t (Scott.code t)) (conj ht code)),
    (observes s),(observes ha),(observes hc),alive in h.
  cbn [PolicyTrace.observes] in h. unfold Scott.K,Scott.diagonal. intuition discriminate.
Qed.

(** If all observations agree the test accepts every candidate
    vacuously. No branch can then reveal the decision. *)
Theorem classification d : Arrows.scoped 0 d ->
  (answers d <-> ~within mode (i::w) \/ target (i::w)<>input).
Proof.
  intro hd. split.
  - intro h. destruct (lt_dec (used (i::w)) (whnf_round_limit mode)) as [room|miss];[|now left].
    destruct (target (i::w)) eqn:result;[exfalso;exact (no_classifier hd room result h)|right;discriminate|right;discriminate].
  - intros flat t ht a c ha hc.
    assert (s:Arrows.scoped 0 (Scott.test d (Scott.code t) a c))
      by exact (conj (conj (conj hd (Scott.code_closed t)) ha) hc).
    rewrite (observes s),(observes ha),(observes hc).
    destruct (target (i::w));cbn [PolicyTrace.observes];intuition congruence.
Qed.
End Diagonal.

Print Assumptions observes.
Print Assumptions no_classifier.
Print Assumptions classification.
