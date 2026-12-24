(** On the ordinary image, transitive closure at one fuel is exactly
    two successful calls at that same fuel. The least such fuel is
    computable without enumerating intermediate programs. *)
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

Section Labels.
Variable bit : nat -> bool.

Definition pair G f t u :=
  exists w, AtomEquality.test bit G t w f=Accept tt /\ AtomEquality.test bit G w u f=Accept tt.

Theorem insert G f t u : FlipChain.linked bit G f t u ->
  exists w, FlipBridge.insertion t w /\
    AtomEquality.test bit G t w f=Accept tt /\ AtomEquality.test bit G w u f=Accept tt.
Proof.
  intros [m [n [a [b [l [r [eq [m' [n' [bill route]]]]]]]]]].
  destruct (@FlipBridge.build bit a G t u m f f l m' (le_n _) route)
    as [w [k [valid [budget [left [right ins]]]]]].
  exists w. split;[exact ins|]. split.
  - apply (@FlipPublic.given bit G t w m k a a f l valid). repeat split;assumption.
  - apply (@FlipPublic.given bit G w u k n a b f valid r). repeat split;assumption.
Qed.

Theorem realize G f t u :
  FlipChain.linked bit G f t u -> pair G f t u.
Proof. intro l. destruct (insert l) as [w [_ both]]. now exists w. Qed.

Lemma compose G f t middle u :
  FlipChain.walk bit G f t middle u -> FlipChain.linked bit G f t u.
Proof.
  revert t. induction middle as [|v rest ih];intros t h.
  - apply FlipChain.single,h.
  - destruct h as [first further].
    eapply FlipChain.join;[apply FlipChain.single,first|apply ih,further].
Qed.

Theorem compress G f t u :
  (exists middle, FlipChain.walk bit G f t middle u) <-> pair G f t u.
Proof.
  split.
  - intros [middle path]. apply realize. eapply compose;exact path.
  - intros [w both]. exists [w]. exact both.
Qed.

Theorem one_step G f t u :
  (exists middle, FlipChain.walk bit G f t middle u) ->
  AtomEquality.test bit G t u f<>Accept tt ->
  exists w, Arrows.step w t /\
    AtomEquality.test bit G t w f=Accept tt /\ AtomEquality.test bit G w u f=Accept tt.
Proof.
  intros [middle route] no. destruct (insert (compose route)) as [w [ins [l r]]].
  destruct (FlipBridge.contracts ins) as [->|step];[contradiction|].
  exists w. auto.
Qed.

Theorem exact_budget G t u f :
  (exists middle, FlipChain.walk bit G f t middle u) <->
  (exists k, FlipTariff.target bit G t u=Some k /\ k<=f).
Proof.
  rewrite FlipTariff.exact. split;[intros [middle path];eapply compose;exact path|].
  intro h. apply compress,realize,h.
Qed.

Theorem threshold G t u k :
  FlipTariff.target bit G t u=Some k ->
  (forall f, pair G f t u <-> k<=f) /\
  k <= fst (AtomDecision.forecast bit G t u) <= k+2.
Proof.
  intro found. assert (spec : forall f, pair G f t u <-> k<=f).
  { intro f. rewrite <-compress,exact_budget,found. split.
    - intros [x [e le]]. now injection e as ->.
    - intro le. exists k. auto. }
  split;[exact spec|].
  pose proof (proj2 (spec k) (le_n _)) as at_k.
  destruct (proj2 (@compress G k t u) at_k) as [path run].
  pose proof (FlipChain.path run) as direct.
  apply AtomDecision.accepted in direct. split;[|tauto].
  apply spec,realize,FlipChain.single,AtomDecision.accepted. split;[apply le_n|tauto].
Qed.

End Labels.

Print Assumptions insert.
Print Assumptions realize.
Print Assumptions one_step.
Print Assumptions compose.
Print Assumptions compress.
Print Assumptions exact_budget.
Print Assumptions threshold.
