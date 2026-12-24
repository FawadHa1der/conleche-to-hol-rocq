(** When does the diagonal test still separate programs? Allow any
    choice of arrow annotations, including a fresh choice for each
    binder of each complete test. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView BottomSelf PrefixMatchAlias SpineTrap SpineTrapWords.
From Joint Require BottomRawInfer ReferenceWhnfProgram Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import WordFlow.

From Joint Require Import WordImage.

From Joint Require WordTrace.

Section Diagonal.
Variables (b:Arrows.tree) (good:bool) (ps:list name) (p:nat->expr)
  (q:nat->VExpr) (colour:tm unit -> tm Arrows.tree) (w:list op).
Hypotheses (rd:reads ps 0 p q) (erase:forall t,forget (colour t)=t).

Definition succeeds t :=
  exists f y,whnf f (table b good) ps empty_context (wrap w (emit p (colour t)))=Accept y.

Lemma observes t : Arrows.scoped 0 t ->
  (succeeds t <-> fits w /\ (live w=false \/ wh_halts t)).
Proof.
  intro sc. assert (sc':Arrows.scoped 0 (colour t)).
  { apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)). change (Arrows.scoped 0 (forget (colour t))). now rewrite (erase t). }
  unfold succeeds. rewrite (@WordTrace.halts b good ps empty_context 0 p q _ ltac:(intros i lt;lia)
    sc' rd w),(erase t). reflexivity.
Qed.

Definition answers d := forall t, Arrows.scoped 0 t ->
  forall a c, Arrows.scoped 0 a -> Arrows.scoped 0 c ->
    (succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test d (Scott.code t) a c) <-> succeeds a)) /\
    (~succeeds (app t (Scott.code t)) ->
      (succeeds (Scott.test d (Scott.code t) a c) <-> succeeds c)).

Lemma no_classifier d : Arrows.scoped 0 d -> fits w -> live w=true -> ~answers d.
Proof.
  intros hd high alive h. apply (Scott.no_decider hd).
  intros t ht a c ha hc. specialize (h t ht a c ha hc).
  pose proof (Scott.code_closed t) as code.
  assert (s : Arrows.scoped 0 (Scott.test d (Scott.code t) a c))
    by exact (conj (conj (conj hd code) ha) hc).
  rewrite (observes (t:=app t (Scott.code t)) (conj ht code)),
    (observes s),(observes ha),(observes hc),alive in h.
  unfold Scott.K,Scott.diagonal. intuition discriminate.
Qed.

(** If all observations agree the test accepts every candidate
    vacuously. No branch can then reveal the decision. *)
Theorem classification d : Arrows.scoped 0 d ->
  (answers d <-> ~fits w \/ live w=false).
Proof.
  intro hd. split.
  - intro h. destruct (lt_dec (length_used w) normal_whnf_rounds) as [room|miss];[|now left].
    destruct (live w) eqn:mode;[exfalso;exact (no_classifier hd room mode h)|now right].
  - intros flat t ht a c ha hc.
    assert (s:Arrows.scoped 0 (Scott.test d (Scott.code t) a c))
      by exact (conj (conj (conj hd (Scott.code_closed t)) ha) hc).
    rewrite (observes s),(observes ha),(observes hc). tauto.
Qed.
End Diagonal.

Print Assumptions observes.
Print Assumptions no_classifier.
Print Assumptions classification.
