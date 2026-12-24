(** Joint decision with no output promise, at every positive arity.
    Numbers are indexed by k, where the actual arity is U = S k. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.
From Joint Require Import ZeroFaceExamples.
From Joint Require Import AxisPrefix.
From Joint Require Import AxisPrefixRow AxisPrefixOrigin AxisPrefixSpectrum
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenBoard HiddenSolve UnaryBlind.
From Joint Require Import BlindRow BlindRowBlock BlindRowMachine HiddenLower HiddenWitness
  BlindRowHard BlindRowExact.
From Joint Require Import BothTotal BothTotalLower BothTotalExact.
From Joint Require Import JointTotal JointTotalUpper JointTotalLower JointTotalUnary.

Definition minimum k := match k with 0 => 4 | _ => 2 * S k + 3 end.
Definition ceiling k c := match k with 0 => S c | _ => S (S c) end.

Theorem enough k H : (forall c, ceiling k c <= H c) ->
  exists t:strategy (minimum k), solves k t /\ safe k t H.
Proof.
  intro bound. destruct k as [|k].
  - exists unary. exact (conj JointTotalUnary.upper (JointTotalUnary.height bound)).
  - replace (minimum (S k)) with (S (S (S k) + (S (S k)+2))) by (unfold minimum;lia).
    exists (inspect (S (S k))). split;[apply JointTotalUpper.upper|].
    apply JointTotalUpper.height. exact bound.
Qed.

Theorem necessary k n H (t:strategy n) : solves k t -> safe k t H ->
  minimum k <= n /\ forall c, ceiling k c <= H c.
Proof.
  intros ok cap. destruct k as [|k].
  - exact (conj (JointTotalUnary.lower ok) (JointTotalUnary.height_lower ok cap)).
  - exact (conj (@JointTotalLower.lower (S k) n t ltac:(lia) ok)
      (@JointTotalLower.height_lower (S k) n t H ltac:(lia) ok cap)).
Qed.

Theorem spectrum k n H :
  ((exists t:strategy n, solves k t /\ safe k t H) <->
    minimum k <= n /\ forall c, ceiling k c <= H c).
Proof.
  split.
  - intros [t [ok cap]]. exact (necessary ok cap).
  - intros [le bound]. induction le as [|n le ih].
    + exact (@enough k H bound).
    + destruct ih as [t [ok cap]]. exists (ask_input [] (fun _ => t)).
      split;[exact ok|]. intros u v wu wv. split.
      * intros [|i];cbn;lia.
      * exact (cap u v wu wv).
Qed.

Theorem cost k n H :
  ((exists t:strategy n, forall u v, vlevel_wf (S k) u -> vlevel_wf (S k) v ->
    (result t u v = true <-> promise (S k) v /\ collapsed (env k u v)) /\
    within t u v (H (val [] v))) <->
    minimum k <= n /\ forall c, ceiling k c <= H c).
Proof.
  rewrite <- spectrum. split.
  - intros [t both]. exists t. split;intros u v wu wv.
    + destruct (both u v wu wv) as [ok _]. rewrite ok,equivalence. tauto.
    + exact (proj2 (both u v wu wv)).
  - intros [t [ok cap]]. exists t. intros u v wu wv. split.
    + rewrite (ok u v wu wv),equivalence. tauto.
    + exact (cap u v wu wv).
Qed.

Corollary no_fixed k n h (t:strategy n) :
  solves k t -> ~ safe k t (fun _ => h).
Proof. intros ok cap. pose proof (proj2 (necessary ok cap) h). destruct k;cbn in *;lia. Qed.

Print Assumptions enough.
Print Assumptions necessary.
Print Assumptions spectrum.
Print Assumptions cost.
Print Assumptions no_fixed.
