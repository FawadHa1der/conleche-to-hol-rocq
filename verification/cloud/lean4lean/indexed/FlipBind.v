(** Closed instances of the two-unit gap can be lifted under
    fresh binders without losing either unit. *)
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
From Joint Require FlipPublic ShapeAlphaBase.
From Joint Require Import FlipCap.
From Joint Require Import FlipRoute.
From Joint Require FlipChain.
Import AtomTight.
From Joint Require Import FlipSharp.
From Joint Require ArrowMachine.
From Joint Require FlipClosed.
From Joint Require FlipBoundary.
From Joint Require FlipBridge.
From Joint Require FlipTariff.
From Joint Require FlipClosure.
From Joint Require FlipDiagonal.

Section Labels.
Variable bit : nat -> bool.

Lemma weaken t G H :
  Arrows.scoped (length G) t -> analyze bit (G++H) t=analyze bit G t.
Proof.
  revert G. induction t as [i|x t ih|g ig v iv];intros G sc;cbn [analyze].
  - now rewrite nth_error_app1 by exact sc.
  - pose proof (ih (x::G) sc) as eq. cbn [List.app] in eq. now rewrite eq.
  - now rewrite (ig _ (proj1 sc)),(iv _ (proj2 sc)).
Qed.

Definition apart t u := body bit t<>body bit u.

Lemma bind_apart x t u : apart t u -> apart (Arrows.lam x t) (Arrows.lam x u).
Proof.
  unfold apart. rewrite !AtomProof.lambda. congruence.
Qed.

Lemma bind_price x t u a :
  apart t u -> self bit x <= price bit t u a ->
  price bit (Arrows.lam x t) (Arrows.lam x u) (arr x a)=S (price bit t u a).
Proof.
  intros ne le. rewrite price_step. destruct (core_alpha_eq _ _) eqn:k.
  - exfalso. apply (@bind_apart x _ _ ne),shortcut,k.
  - now rewrite Nat.max_r by assumption.
Qed.

Definition ready G t a f := exists i, analyze bit G t=(i,returns a) /\ S i<=f.

Lemma bind_ready x G t a f : 1<=f -> ready (x::G) t a f ->
  ready G (Arrows.lam x t) (arr x a) (S f).
Proof.
  intros le [i [read enough]]. exists (Nat.max 1 i).
  split;[cbn [analyze];now rewrite read|lia].
Qed.

Definition triple G t u v a f :=
  witness bit G t u v a f /\ apart t u /\ apart u v /\ apart t v.

Lemma bind x G t u v a f : 1<=f -> self bit x<=f ->
  triple (x::G) t u v a f ->
  triple G (Arrows.lam x t) (Arrows.lam x u) (Arrows.lam x v) (arr x a) (S f).
Proof.
  intros le fee [[l [m [r [bill [left [right direct]]]]]] [tu [uv tv]]].
  split.
  - unfold witness.
    split;[apply bind_ready;assumption|]. split;[apply bind_ready;assumption|].
    split;[apply bind_ready;assumption|].
    split;[eapply Nat.le_trans;[apply grow|lia]|].
    rewrite (@bind_price x t u a tu ltac:(lia)),(@bind_price x u v a uv ltac:(lia)),
      (@bind_price x t v a tv ltac:(lia)). repeat split;lia.
  - repeat split;apply bind_apart;assumption.
Qed.

Lemma start G :
  triple G (FlipClosed.selector 0 0) (FlipClosed.redex 0) (FlipClosed.selector 0 1)
    (FlipClosed.result_type 0) 3.
Proof.
  split.
  - unfold witness.
    assert (closed : forall t, Arrows.scoped 0 t -> analyze bit G t=analyze bit [] t)
      by (intros t sc;exact (@weaken t [] G sc)).
    rewrite (closed (FlipClosed.selector 0 0) ltac:(cbn;auto)),
      (closed (FlipClosed.selector 0 1) ltac:(cbn;auto)),
      (closed (FlipClosed.redex 0) ltac:(cbn;auto)).
    exact (FlipClosed.closed bit 0).
  - repeat split;unfold apart;discriminate.
Qed.

End Labels.

Print Assumptions weaken.
Print Assumptions bind_price.
Print Assumptions bind.
Print Assumptions start.
