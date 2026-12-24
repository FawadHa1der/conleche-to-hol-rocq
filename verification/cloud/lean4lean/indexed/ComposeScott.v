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

From Joint Require Scott.
Section Family.
Variables (a0:Arrows.tree) (gs:graph) (w:word).
Hypothesis ok:valid gs.
Hypothesis vis:below (length gs) w.
Variable colour:tm unit -> tm Arrows.tree.
Hypothesis erase:forall t, forget (colour t)=t.
Definition succeeds mode t := exists y,returns mode (table a0 gs) [] empty_context (calls w (body (colour t))) y.

Theorem observes mode t : Arrows.scoped 0 t ->
  (succeeds mode t <-> pay (scores gs) w<whnf_round_limit mode /\ wh_halts t).
Proof.
  intro sc. assert (sc':Arrows.scoped 0 (colour t)).
  { apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite (erase t). }
  assert (pg:program empty_context (body (colour t))).
  { exists 0,BottomWorld.bottom,(colour t). auto. split;[intros j lt;lia|]. auto. }
  unfold succeeds. rewrite (@ComposeImage.halts mode [] empty_context a0 _ _ _ ok vis pg).
  unfold room. now rewrite (erase t).
Qed.

Definition answers mode d := forall t, Arrows.scoped 0 t ->
  forall a c, Arrows.scoped 0 a -> Arrows.scoped 0 c ->
    (succeeds mode (app t (Scott.code t)) ->
      (succeeds mode (Scott.test d (Scott.code t) a c) <-> succeeds mode a)) /\
    (~succeeds mode (app t (Scott.code t)) ->
      (succeeds mode (Scott.test d (Scott.code t) a c) <-> succeeds mode c)).

Theorem classifier mode d : Arrows.scoped 0 d ->
  (answers mode d <-> whnf_round_limit mode<=pay (scores gs) w).
Proof.
  intro hd. assert (closed:forall t a c, Arrows.scoped 0 a -> Arrows.scoped 0 c ->
    Arrows.scoped 0 (Scott.test d (Scott.code t) a c))
    by (intros t a c ha hc; exact (conj (conj (conj hd (Scott.code_closed t)) ha) hc)).
  split.
  - intros h. apply Nat.nlt_ge. intro room. apply (Scott.no_decider hd).
    intros t ht a c ha hc. specialize (h t ht a c ha hc).
    rewrite (observes mode (t:=app t (Scott.code t)) (conj ht (Scott.code_closed t))),
      (observes mode (closed t a c ha hc)),(observes mode ha),(observes mode hc) in h.
    unfold Scott.K,Scott.diagonal. tauto.
  - intros miss t ht a c ha hc. rewrite (observes mode (closed t a c ha hc)),(observes mode ha),(observes mode hc).
    pose proof (proj1 (Nat.le_ngt _ _) miss). tauto.
Qed.
End Family.

Print Assumptions observes.
Print Assumptions classifier.
