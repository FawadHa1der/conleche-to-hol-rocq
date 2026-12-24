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

From Joint Require Import PrefixMatchBridge MotiveDeclHistory.
From Joint Require SpineRun SpineAdmit SpineType BottomCheck PolicyTrace.

From Joint Require Import PolicyHistory.

From Joint Require Import PrefixMatchStream PolicyPublic.
From Joint Require PrefixMatchDelta BottomAdmit BottomNormal BottomProgram
  DLeafMachine DLeafRealize SafeBeta.

From Joint Require Import LinkedDelta.

From Joint Require LinkedBeta LinkedFold LinkedTrace.

From Joint Require Import SeedGraph.

From Joint Require Import SeedCost.

From Joint Require Import SeedStep.

From Joint Require Import SeedRounds.

From Joint Require Import SeedImage.
From Joint Require ReferenceInfer ReferencePublic.

From Joint Require Import SeedDelta.

From Joint Require Import SeedFold.

From Joint Require Import SeedTyped.
From Joint Require SeedCheck SeedInfer.

From Joint Require Import SeedTower SeedInstall.
From Joint Require SeedTowerType.

From Joint Require Import SeedScott.

Theorem run b m n mode ps g f :
  whnf_method (checker_mode mode (S f) (table b m) ps) g (raw_term (example b m (S n)))=
  if ((match n with 0=>1 | S _=>2 end)<=?f) && (S n*S m<?whnf_round_limit mode)
  then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  rewrite (@SeedImage.method mode _ ps g 0 _ f ltac:(intros i lt;lia) (closed b m (S n))).
  apply threshold.
Qed.

Theorem split_policy b ps g :
  let e:=table b 315 in let x:=raw_term (example b 315 317) in
  (forall f,whnf f e ps g x=Decline OutOfFuel) /\
  (forall f,whnf_method (checker_mode EagerReduction f e ps) g x=
    if 3<=?f then Accept (body (ident b)) else Decline OutOfFuel).
Proof.
  intros e x. destruct (gap b e ps g) as [fail success]. split;intros [|f];try reflexivity.
  - exact (eq_trans (@SeedImage.public e ps g 0 _ f ltac:(intros i lt;lia) (closed b 315 317)) (fail f)).
  - exact (eq_trans (@SeedImage.method EagerReduction e ps g 0 _ f ltac:(intros i lt;lia)
      (closed b 315 317)) (success f)).
Qed.

Theorem witness :
  let b:=leaf 0 in let e:=table b 315 in let z:=example b 315 317 in
  check_declarations 2 [] (inputs b 315)=Accept e /\ certifiable e /\
  check 2 e [] empty_context (raw_term z) (paint (D b))=Accept tt /\
  (forall f,whnf f e [] empty_context (raw_term z)=Decline OutOfFuel) /\
  (forall f,whnf_method (checker_mode EagerReduction f e []) empty_context (raw_term z)=
    if 3<=?f then Accept (body (ident b)) else Decline OutOfFuel).
Proof.
  intros b e z. split;[exact (@SeedInstall.public b 315 2 (Nat.le_refl 2))|].
  split;[exact (certified_table b 315)|]. split;[exact (SeedTowerType.checking b 315 316 2)|].
  exact (split_policy b [] empty_context).
Qed.

Theorem switch b colour : (forall t,forget (colour t)=t) ->
  forall t, Arrows.scoped 0 t ->
    ~succeeds b 315 316 colour NormalReduction t /\
    (succeeds b 315 316 colour EagerReduction t <-> wh_halts t).
Proof.
  intros erase t scope.
  rewrite (@observes b 315 316 colour erase NormalReduction t scope),
    (@observes b 315 316 colour erase EagerReduction t scope).
  destruct window as [_ [miss room]]. split.
  - intros [bad _]. exact (proj1 (Nat.le_ngt _ _) miss bad).
  - split;[tauto|intro ok;exact (conj room ok)].
Qed.

Print Assumptions run.
Print Assumptions split_policy.
Print Assumptions witness.
Print Assumptions switch.
