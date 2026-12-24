(** Arbitrarily many successful equality checks at one fuel compose
    with a single budget increase of two, independent of path length. *)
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

Section Labels.
Variable bit : nat -> bool.

Lemma via_type a b f x y : classify bit a=classify bit b ->
  (via bit a f x y <-> via bit b f x y).
Proof.
  revert b f x y. induction a as [i|a ia c ic];intros [j|b d] f x y eq;
    try discriminate;rewrite !open_via,(@same_fallback bit _ _ eq).
  - reflexivity.
  - cbn [classify] in eq. injection eq as ab cd.
    destruct x,y;try reflexivity. unfold self.
    rewrite (@same_bill bit a a b b ab ab),(ic d _ _ _ cd). reflexivity.
Qed.

Definition linked G f t u :=
  exists m n a b, analyze bit G t=(m,returns a) /\ analyze bit G u=(n,returns b) /\
    classify bit a=classify bit b /\ S m<=f /\ S n<=f /\ self bit a<=f /\
    via bit a f (body bit t) (body bit u).

Lemma single G f t u : AtomEquality.test bit G t u f=Accept tt -> linked G f t u.
Proof.
  intro ok. destruct (@FlipPublic.extract bit G t u f ok)
    as [m [n [a [b [l [r [eq [m' [n' [h p]]]]]]]]]].
  exists m,n,a,b. repeat split;try assumption. now apply enter.
Qed.

Lemma join G f t u v : linked G f t u -> linked G f u v -> linked G f t v.
Proof.
  intros [m [n [a [b [l [r [eq [m' [_ [h p]]]]]]]]]]
         [i [j [c [d [s [z [agree [_ [j' [_ q]]]]]]]]]].
  rewrite r in s. injection s as <- <-.
  exists m,j,a,d. repeat split;try assumption.
  - now rewrite eq.
  - eapply transitive;[exact p|]. now apply (@via_type a b _ _ _ eq).
Qed.

Lemma finish G f t u : linked G f t u -> AtomEquality.test bit G t u (f+2)=Accept tt.
Proof.
  intros [m [n [a [b [l [r [eq [m' [n' [h p]]]]]]]]]].
  apply (@FlipPublic.given bit G t u m n a b _ l r).
  split;[assumption|]. unfold FlipPublic.within. unfold self in h.
  repeat split;try lia. apply leave,p.
Qed.

(** The list contains the intermediate programs only. Every path
    includes at least one call, even when the list is empty. *)
Fixpoint walk G f t (middle:list (tm Arrows.tree)) u : Prop :=
  match middle with
  | [] => AtomEquality.test bit G t u f=Accept tt
  | v::rest => AtomEquality.test bit G t v f=Accept tt /\ walk G f v rest u
  end.

Theorem path G f t middle u :
  walk G f t middle u -> AtomEquality.test bit G t u (f+2)=Accept tt.
Proof.
  intro h. apply finish. revert t h. induction middle as [|v rest ih];intros t h.
  - apply single,h.
  - destruct h as [first further]. eapply join;[apply single,first|apply ih,further].
Qed.

Corollary triangle G f t u v :
  AtomEquality.test bit G t u f=Accept tt ->
  AtomEquality.test bit G u v f=Accept tt ->
  AtomEquality.test bit G t v (f+2)=Accept tt.
Proof. intros a b. apply (@path G f t [u] v). split;assumption. Qed.

End Labels.

Print Assumptions via_type.
Print Assumptions single.
Print Assumptions join.
Print Assumptions finish.
Print Assumptions path.
Print Assumptions triangle.
