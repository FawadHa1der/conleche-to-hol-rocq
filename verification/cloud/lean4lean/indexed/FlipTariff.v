(** The bottleneck for arbitrary positive-length chains. Each shared
    lambda prefix offers the option of taking a mixed comparison at
    that point. Minimize over these options and the direct route. *)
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

Section Labels.
Variable bit : nat -> bool.

Fixpoint tariff a t u {struct a} :=
  if core_alpha_eq (body bit t) (body bit u) then 1 else
  match a,t,u with
  | arr p q, Arrows.lam _ s, Arrows.lam _ v =>
    Nat.min (S (fallback bit a)) (S (Nat.max (self bit p) (tariff q s v)))
  | _,_,_ => S (fallback bit a)
  end.

Lemma unfold_tariff a t u :
  tariff a t u =
  if core_alpha_eq (body bit t) (body bit u) then 1 else
  match a,t,u with
  | arr p q, Arrows.lam _ s, Arrows.lam _ v =>
    Nat.min (S (fallback bit a)) (S (Nat.max (self bit p) (tariff q s v)))
  | _,_,_ => S (fallback bit a)
  end.
Proof. destruct a;reflexivity. Qed.

Lemma exact_tariff a f t u :
  tariff a t u<=f <-> via bit a f (body bit t) (body bit u).
Proof.
  revert a t u. induction f as [f ih] using lt_wf_ind;intros a t u.
  rewrite unfold_tariff,open_via.
  destruct (core_alpha_eq _ _) eqn:k.
  - split.
    + intro one. right;left. split;[now apply shortcut|tauto].
    + intros [cheap|[[_ [_ one]]|step]];try lia.
      destruct a,t,u;try contradiction. rewrite !AtomProof.lambda in step. tauto.
  - assert (drop : (body bit t=body bit u /\ false=true /\ 1<=f) <-> False)
      by (split;[intros [_ [bad _]];discriminate|tauto]).
    rewrite drop.
    destruct a as [i|p q],t as [i'|x s|g v],u as [j|y w|h r];try (split;
      [intro good;now left|intros [ok|[bad|impossible]];[assumption|contradiction|contradiction]]).
    rewrite !AtomProof.lambda.
    destruct f as [|n];[lia|].
    rewrite <-(ih (S n-1) ltac:(lia) q s w). lia.
Qed.

Definition target G t u : option nat :=
  let x:=analyze bit G t in let y:=analyze bit G u in
  match snd x,snd y with
  | returns a,returns b =>
    if AtomCompare.same bit a b then
      Some (Nat.max (S (Nat.max (fst x) (fst y)))
        (Nat.max (self bit a) (tariff a t u)))
    else None
  | _,_ => None
  end.

Theorem exact G t u f :
  (exists k, target G t u=Some k /\ k<=f) <-> FlipChain.linked bit G f t u.
Proof.
  split.
  - intros [k [found bound]]. unfold target in found.
    destruct (analyze bit G t) as [m [a|e]] eqn:l,(analyze bit G u) as [n [b|d]] eqn:r;
      cbn [fst snd] in found;try discriminate.
    destruct (AtomCompare.same bit a b) eqn:eq;[|discriminate]. injection found as <-.
    change (Nat.max (S (Nat.max m n)) (Nat.max (self bit a) (tariff a t u))<=f) in bound.
    exists m,n,a,b. repeat split;try assumption;try lia.
    + apply AtomCompare.agrees,eq.
    + apply exact_tariff. lia.
  - intros [m [n [a [b [l [r [eq [m' [n' [bill via']]]]]]]]]].
    unfold target. rewrite l,r. cbn [fst snd]. rewrite (proj2 (AtomCompare.agrees bit a b) eq).
    apply exact_tariff in via'. eexists. split;[reflexivity|lia].
Qed.

End Labels.

Print Assumptions exact_tariff.
Print Assumptions exact.
