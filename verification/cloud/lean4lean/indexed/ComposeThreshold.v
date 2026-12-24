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
From Joint Require Import ComposeSwitch.
From Joint Require ComposeOpt ComposeMax.

Lemma limits : normal_whnf_rounds<eager_whnf_rounds.
Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.

Lemma agree ps g a gs w x f : valid gs -> below (length gs) w -> program g x ->
  ~window gs w ->
  whnf_method (checker_mode NormalReduction f (table a gs) ps) g (calls w x)=
  whnf_method (checker_mode EagerReduction f (table a gs) ps) g (calls w x).
Proof.
  intros ok vis pg outside. destruct f as [|f];[reflexivity|].
  rewrite (@method NormalReduction ps g a _ _ _ _ ok vis pg),
          (@method EagerReduction ps g a _ _ _ _ ok vis pg).
  unfold answer. change (whnf_round_limit NormalReduction) with normal_whnf_rounds.
  change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
  unfold window in outside.
  destruct (Nat.ltb_spec (pay (scores gs) w) normal_whnf_rounds) as [lt|le],
    (Nat.ltb_spec (pay (scores gs) w) eager_whnf_rounds) as [lt'|le'];try reflexivity.
  - exfalso. exact (proj1 (Nat.le_ngt _ _) le' (Nat.lt_trans _ _ _ lt limits)).
  - exfalso. exact (outside (conj le lt')).
Qed.

Theorem small ps g a gs w x f : valid gs -> below (length gs) w -> program g x ->
  size gs+length w<=40 ->
  whnf_method (checker_mode NormalReduction f (table a gs) ps) g (calls w x)=
  whnf_method (checker_mode EagerReduction f (table a gs) ps) g (calls w x).
Proof.
  intros ok vis pg short. apply agree;try assumption.
  intros [le _]. exact (proj1 (Nat.le_ngt _ _) le (@ComposeMax.small gs w short)).
Qed.

Theorem minimum g a gs w t : valid gs -> below (length gs) w -> program g (body t) ->
  switches (table a gs) g (calls w (body t)) -> 41<=size gs+length w.
Proof.
  intros ok vis pg sw. apply (@criterion a gs w t g ok vis pg) in sw as [[low _] _].
  apply Nat.nlt_ge. intro lt. apply (proj1 (Nat.lt_succ_r _ 40)) in lt.
  exact (proj1 (Nat.le_ngt _ _) low (@ComposeMax.small gs w lt)).
Qed.

Theorem sharp n :
  (exists gs w, size gs+length w<=n /\ ComposePublic.executes (leaf 0) gs w 2 /\
    switches (table (D (leaf 0)) gs) empty_context (calls w (body (ident (leaf 0))))) <->
  41<=n.
Proof.
  split.
  - intros (gs & w & budget & yes & sw).
    apply ComposePublic.public in yes as [ok [vis _]].
    exact (Nat.le_trans _ _ n (@minimum _ _ _ _ _ ok vis (local_identity _ _) sw) budget).
  - intro enough. destruct ComposeMax.switch as (gs & w & ok & vis & _ & _ & cost & fits).
    exists gs,w. split;[now rewrite cost|]. split.
    + rewrite ComposePublic.public,ComposePublic.fixed. auto.
    + now apply (proj2 (@separates (leaf 0) _ _ ok vis)).
Qed.

Print Assumptions limits.
Print Assumptions agree.
Print Assumptions small.
Print Assumptions minimum.
Print Assumptions sharp.
