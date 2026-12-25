(** Public admission and original-history readback for chains of frames. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream.
From Joint Require SpineInfer DLeafSimple DLeafMachine.
From Weave Require Frame Chain.
From Weave Require Import Series SeriesCert.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation derives := (typed (DLeafSimple.compatible bit)).

Definition pack y:=make (Chain.key y) (Chain.dom y) (Chain.cod y) (Frame.frame (Chain.args y)).
Definition chain ys n a b t:=map pack ys++[make n a b t].

Lemma append xs ys u : Frame.feed u (xs++ys)=Frame.feed (Frame.feed u xs) ys.
Proof. induction xs as [|x xs ih] in u|-*;[reflexivity|exact (ih (Arrows.app u x))]. Qed.


Lemma query ys n a b t x : SpineInfer.term (path (chain ys n a b t)) x=Chain.query ys n x.
Proof.
  induction ys as [|y ys ih];[reflexivity|].
  change (EApp (EConst (Chain.key y) []) (SpineInfer.term (path (chain ys n a b t)) x)=Chain.query (y::ys) n x).
  now rewrite ih.
Qed.

Lemma hit ys n a b t : NoDup (names (chain ys n a b t)) -> Chain.hit (rows (chain ys n a b t)) n a b t.
Proof.
  intro nd. apply (@installed (chain ys n a b t) nd (make n a b t)). apply in_or_app;now right;left.
Qed.

Lemma installed ys n a b t : NoDup (names (chain ys n a b t)) -> Forall (Chain.installed (rows (chain ys n a b t))) ys.
Proof.
  intro nd. apply Forall_forall. intros y mem. apply (@Series.installed (chain ys n a b t) nd (pack y)).
  apply in_or_app;left. now apply in_map.
Qed.

Lemma plug ys n a b t x : Forall Chain.closed ys ->
  contract (chain ys n a b t) x=Frame.feed (Arrows.sub 0 x t) (Chain.pending ys).
Proof.
  intro all. induction all as [|y ys sc _ ih];[reflexivity|].
  rewrite Chain.push,append.
  change (Arrows.sub 0 (contract (chain ys n a b t) x) (Frame.frame (Chain.args y))=Frame.feed (Frame.feed (Arrows.sub 0 x t) (Chain.pending ys)) (Chain.args y)).
  unfold Frame.frame. now rewrite Frame.plug,ih.
Qed.

Theorem assembled ys n a b t d : route a (chain ys n a b t) d -> Forall valid (chain ys n a b t) -> Forall Chain.closed ys ->
  derives [a] (Frame.feed t (Chain.pending ys)) d.
Proof.
  intros way ok all. induction all as [|y ys sc _ ih] in d,way,ok|-*.
  - inversion way;subst. exact (Forall_inv ok).
  - rewrite Chain.push,append. inversion way;subst.
    apply (@Frame.typed _ (Chain.dom y));[apply ih;[assumption|exact (Forall_inv_tail ok)]|exact (Forall_inv ok)|exact sc].
Qed.

Theorem composed ys n a b t tr E d G x : certified (rows (chain ys n a b t)) tr E -> route a (chain ys n a b t) d ->
  Forall Chain.closed ys -> derives G x a ->
  VIsDefEq E 0 (telescope G) (SpineInfer.readback (path (chain ys n a b t)) x)
    (labelled B (Frame.feed (Arrows.sub 0 x t) (Chain.pending ys))) (A d).
Proof.
  intros state way all arg. rewrite <-(@plug ys n a b t x all).
  exact (@SeriesCert.composed (chain ys n a b t) tr E state a (chain ys n a b t) d G x way (incl_refl _) arg).
Qed.

Print Assumptions append.
Print Assumptions query.
Print Assumptions hit.
Print Assumptions installed.
Print Assumptions plug.
Print Assumptions assembled.
Print Assumptions composed.
