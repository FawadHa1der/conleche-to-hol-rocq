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

(** The least weight that suppresses every local observation, including
    a typed identity. The weight counts only the forwarding prefix. *)
Definition boundary mode :=
  match mode with NormalReduction=>41 | EagerReduction=>49 end.

Lemma previous mode :
  ComposeOpt.peak (boundary mode-1)<whnf_round_limit mode.
Proof.
  destruct mode;[exact ComposeOpt.forty|].
  apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Lemma first mode :
  whnf_round_limit mode<=ComposeOpt.peak (boundary mode).
Proof.
  destruct mode;[exact (proj1 ComposeOpt.crossing)|].
  apply Nat.leb_le. vm_compute. reflexivity.
Qed.

Definition silent mode gs w :=
  forall a ps g x,program g x -> forall f,
  whnf_method (checker_mode mode f (table a gs) ps) g (calls w x)=Decline OutOfFuel.

Theorem collapse mode gs w : valid gs -> below (length gs) w ->
  (silent mode gs w <-> whnf_round_limit mode<=pay (scores gs) w).
Proof.
  intros ok vis. split.
  - intro all. apply Nat.nlt_ge. intro low.
    pose proof (@all (D (leaf 0)) [] empty_context _ (local_identity _ (leaf 0)) 3) as no.
    rewrite (@evaluate (leaf 0) _ _ mode _ ok vis),(proj2 (Nat.ltb_lt _ _) low) in no.
    unfold sufficient in no. destruct (pay (scores gs) w) as [|[|k]];discriminate.
  - intros high a ps g x pg [|f];[reflexivity|].
    rewrite (@method mode ps g a _ _ _ _ ok vis pg).
    unfold answer. now rewrite (proj2 (Nat.ltb_ge _ _) high),andb_false_r.
Qed.

Theorem threshold mode n :
  (exists gs w,size gs+length w<=n /\ ComposePublic.executes (leaf 0) gs w 2 /\
    silent mode gs w) <-> boundary mode<=n.
Proof.
  split.
  - intros (gs & w & weight & yes & all). apply ComposePublic.public in yes as [ok [vis _]].
    apply (@collapse mode _ _ ok vis) in all. apply Nat.nlt_ge. intro lt.
    assert (small:size gs+length w<=boundary mode-1) by lia.
    exact (proj1 (Nat.le_ngt _ _) all
      (Nat.le_lt_trans _ _ _ (@ComposeMax.bounded gs w _ small) (previous mode))).
  - intro enough. destruct (ComposeMax.optimal (boundary mode))
      as (gs & w & ok & vis & _ & _ & cost & pay).
    exists gs,w. split;[now rewrite cost|]. split.
    + rewrite ComposePublic.public,ComposePublic.fixed. auto.
    + rewrite (@collapse mode _ _ ok vis),pay. apply first.
Qed.

Print Assumptions previous.
Print Assumptions first.
Print Assumptions collapse.
Print Assumptions threshold.
