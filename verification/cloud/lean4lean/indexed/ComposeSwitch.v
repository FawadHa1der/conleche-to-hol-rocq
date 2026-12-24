From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SeedInstall SpineInfer.

From Joint Require Import ComposeTable ArrowMachine.
From Joint Require PolicyHead PolicyCore PolicyLocal SeedStep ReferenceWhnf.

From Joint Require Import ComposeStep.

From Joint Require Import ComposeRun Universal WeakHead LabelledProgram ArrowReader.
From Joint Require PolicyImage PolicyTrace BottomRawInfer SeedCost SeedImage.
From Joint Require Import ComposeImage.
From Joint Require ComposeAdmit ComposePublic ComposeCert.

Definition switches env g x :=
  (~exists f y,whnf f env [] g x=Accept y) /\
  exists y,returns EagerReduction env [] g x y.
Definition window gs w :=
  normal_whnf_rounds<=pay (scores gs) w /\ pay (scores gs) w<eager_whnf_rounds.
Definition sufficient d f := S (need d)<=?f.

Lemma normal env g w t y :
  (exists f,whnf f env [] g (calls w (body t))=Accept y) <->
  returns NormalReduction env [] g (calls w (body t)) y.
Proof.
  split;intros [[|f] yes];try discriminate;exists (S f);unfold whnf in *;
    rewrite supported in *;assumption.
Qed.

Theorem criterion a gs w t g :
  valid gs -> below (length gs) w -> program g (body t) ->
  (switches (table a gs) g (calls w (body t)) <->
    window gs w /\ wh_halts (forget t)).
Proof.
  intros ok vis pg. unfold switches.
  assert (same:(exists f y,whnf f (table a gs) [] g (calls w (body t))=Accept y) <->
    exists y,returns NormalReduction (table a gs) [] g (calls w (body t)) y).
  { split;[intros [f [y hit]];exists y;apply normal;now exists f|].
    intros [y hit]. apply normal in hit as [f yes]. now exists f,y. }
  rewrite same,(@halts NormalReduction [] g a _ _ _ ok vis pg),
    (@halts EagerReduction [] g a _ _ _ ok vis pg).
  unfold window,room. change (whnf_round_limit NormalReduction) with normal_whnf_rounds.
  change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
  rewrite Nat.le_ngt. tauto.
Qed.

Lemma local_identity g b : program g (body (ident b)).
Proof.
  exists 0,BottomWorld.bottom,(ident b). split;[intros i lt;lia|]. split;[cbn;lia|reflexivity].
Qed.

Theorem evaluate b gs w mode f : valid gs -> below (length gs) w ->
  let d:=pay (scores gs) w in
  whnf_method (checker_mode mode f (table (D b) gs) []) empty_context (calls w (body (ident b)))=
  if sufficient d f && (d<?whnf_round_limit mode) then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  intros ok vis. unfold sufficient. destruct f as [|f];[reflexivity|].
  rewrite (@method mode [] empty_context (D b) _ _ _ f ok vis (local_identity _ _)).
  unfold answer. destruct (pay (scores gs) w) as [|[|k]],f;reflexivity.
Qed.

Lemma separates b gs w : valid gs -> below (length gs) w ->
  (switches (table (D b) gs) empty_context (calls w (body (ident b))) <-> window gs w).
Proof.
  intros ok vis. rewrite (@criterion (D b) _ _ _ _ ok vis (local_identity _ _)).
  assert (halt:wh_halts (forget (ident b))).
  { apply (proj1 (PolicyTrace.reaches BottomWorld.bottom (ident b))).
    exists (body (ident b)). split;[constructor|intros z step;inversion step]. }
  tauto.
Qed.

Print Assumptions normal.
Print Assumptions criterion.
Print Assumptions local_identity.
Print Assumptions evaluate.
Print Assumptions separates.
