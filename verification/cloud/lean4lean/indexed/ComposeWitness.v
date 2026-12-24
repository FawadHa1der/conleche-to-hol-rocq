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

From Joint Require Import ComposePeriodUnique.
From Joint Require ComposeScott.

Theorem accepts b f :
  ComposePublic.executes b nine top f <-> ComposePublic.charge b nine top<=f.
Proof.
  rewrite ComposePublic.public. destruct maximum as [ok [vis _]]. tauto.
Qed.

Theorem cheap : ComposePublic.executes (leaf 0) nine top 2.
Proof. rewrite accepts,ComposePublic.fixed. apply Nat.le_refl. Qed.

Lemma expensive d : normal_whnf_rounds<=d -> need d=2.
Proof.
  intro low. assert (h:2<=d) by (apply (Nat.le_trans _ normal_whnf_rounds);[apply Nat.leb_le;reflexivity|exact low]).
  destruct d as [|[|k]];try reflexivity;lia.
Qed.

Theorem normal b f :
  whnf f (table (D b) nine) [] empty_context (calls top (body (ident b)))=Decline OutOfFuel.
Proof.
  destruct maximum as [ok [vis _]]. destruct f as [|f];[reflexivity|].
  unfold whnf. rewrite supported.
  change (whnf_method (checker_mode NormalReduction (S f) (table (D b) nine) [])
    empty_context (calls top (body (ident b)))=Decline OutOfFuel).
  rewrite (@evaluate b _ _ NormalReduction (S f) ok vis).
  change (whnf_round_limit NormalReduction) with normal_whnf_rounds.
  now rewrite (proj2 (Nat.ltb_ge _ _) (proj1 window)),andb_false_r.
Qed.

Theorem eager b f :
  whnf_method (checker_mode EagerReduction f (table (D b) nine) [])
    empty_context (calls top (body (ident b)))=
    if 3<=?f then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  destruct maximum as [ok [vis _]].
  rewrite (@evaluate b _ _ EagerReduction f ok vis). unfold sufficient.
  change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
  now rewrite (expensive (proj1 window)),(proj2 (Nat.ltb_lt _ _) (proj2 window)),andb_true_r.
Qed.

Theorem dichotomy a colour (erase:forall t,forget (colour t)=t) d :
  Arrows.scoped 0 d ->
  ComposeScott.answers a nine top colour NormalReduction d /\
  ~ComposeScott.answers a nine top colour EagerReduction d.
Proof.
  intro sc. destruct maximum as [ok [vis _]].
  rewrite (@ComposeScott.classifier a nine top ok vis colour erase NormalReduction d sc),
    (@ComposeScott.classifier a nine top ok vis colour erase EagerReduction d sc).
  exact (conj (proj1 window) (proj1 (Nat.lt_nge _ _) (proj2 window))).
Qed.

Print Assumptions accepts.
Print Assumptions cheap.
Print Assumptions expensive.
Print Assumptions normal.
Print Assumptions eager.
Print Assumptions dichotomy.
