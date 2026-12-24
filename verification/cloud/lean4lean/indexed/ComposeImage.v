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

Definition need d := match d with 0=>0 | 1=>1 | _=>2 end.
Definition answer env ps g x d m f :=
  if (need d<=?f) && (d<?m)
  then core (match d with 0=>S f | _=>f end) env ps g x
  else Decline OutOfFuel.

Lemma local mode env ps g a x m f p : program g x ->
  run_whnf_rounds (S m) (PolicyLocal.step mode env ps g f) (start a p x)=
  core (if p then f else S f) env ps g x.
Proof.
  intro pg. destruct p.
  - assert (eq:start a true x=SeedStep.start (Some a) x).
    { change (EApp (value a []) x=EApp (body (ident a)) x). unfold ident. rewrite BottomView.lambda. reflexivity. }
    rewrite eq. exact (@SeedStep.local_run mode env ps g (Some a) x f m pg).
  - exact (@SeedStep.local_run mode env ps g None x f m pg).
Qed.
Lemma skipped mode env ps g a x m f d : program g x ->
  skip mode env ps g a f d false m x=answer env ps g x d m f.
Proof.
  intro pg. unfold answer. destruct d as [|k].
  - destruct m as [|m];[reflexivity|]. exact (@local mode env ps g a x m f false pg).
  - rewrite ComposeRun.exact. change (match k with 0=>1|S _=>2 end) with (need (S k)).
    destruct (Nat.ltb_spec (S k) m) as [lt|ge];[|now rewrite andb_false_r].
    destruct (m-S k) as [|r] eqn:rest;[lia|].
    now rewrite (local mode env ps a r f true pg).
Qed.

Theorem method mode ps g a gs w x f :
  valid gs -> below (length gs) w -> program g x ->
  whnf_method (checker_mode mode (S f) (table a gs) ps) g (calls w x)=
    answer (table a gs) ps g x (pay (scores gs) w) (whnf_round_limit mode) f.
Proof.
  intros ok vis pg.
  exact (eq_trans (@simulate mode ps g a f gs w x ok vis false (whnf_round_limit mode))
    (@skipped mode _ ps g a _ _ f _ pg)).
Qed.
Lemma supported env w t : core_supported env (calls w (body t))=true.
Proof. induction w;[apply BottomRawInfer.support|exact IHw]. Qed.
Theorem public ps g a gs w t f :
  valid gs -> below (length gs) w -> program g (body t) ->
  whnf (S f) (table a gs) ps g (calls w (body t))=
    answer (table a gs) ps g (body t) (pay (scores gs) w) normal_whnf_rounds f.
Proof.
  intros ok vis pg. unfold whnf. rewrite supported.
  exact (@method NormalReduction ps g a gs w _ f ok vis pg).
Qed.

Definition returns mode env ps g x y :=
  exists f,whnf_method (checker_mode mode f env ps) g x=Accept y.
Definition room mode gs w := pay (scores gs) w<whnf_round_limit mode.

Theorem image mode ps g a gs w x y :
  valid gs -> below (length gs) w -> program g x ->
  (returns mode (table a gs) ps g (calls w x) y <->
   room mode gs w /\ PolicyImage.image x y).
Proof.
  intros ok vis pg. unfold room. split.
  - intros [[|f] eq];[discriminate|]. rewrite (@method mode ps g a _ _ _ f ok vis pg) in eq.
    unfold answer in eq. destruct ((_<=?_) && (_<?_)) eqn:e;[|discriminate].
    apply andb_true_iff in e as [_ r]. split;[now apply Nat.ltb_lt|].
    exact (PolicyImage.sound pg eq).
  - intros [fits [path normal]].
    destruct (count_path path) as [n steps]. exists (S (n+2)).
    rewrite (@method mode ps g a _ _ _ _ ok vis pg).
    assert (enough:need (pay (scores gs) w)<=n+2)
      by (destruct (pay (scores gs) w) as [|[|d]];cbn [need];lia).
    unfold answer. rewrite (proj2 (Nat.leb_le _ _) enough),(proj2 (Nat.ltb_lt _ _) fits).
    apply (core_complete _ _ pg steps normal). destruct (pay (scores gs) w);lia.
Qed.

Theorem halts mode ps g a gs w t :
  valid gs -> below (length gs) w -> program g (body t) ->
  ((exists y,returns mode (table a gs) ps g (calls w (body t)) y) <->
   room mode gs w /\ WeakHead.wh_halts (forget t)).
Proof.
  intros ok vis pg.
  pose proof (@PolicyTrace.reaches BottomWorld.bottom t) as eq. unfold body in *.
  rewrite <-eq. split.
  - intros [y ret]. apply (@image mode ps g a _ _ _ y ok vis pg) in ret.
    split;[tauto|exists y;tauto].
  - intros [fits [y hit]]. exists y. apply (@image mode ps g a _ _ _ y ok vis pg). auto.
Qed.

Print Assumptions local.
Print Assumptions skipped.
Print Assumptions method.
Print Assumptions supported.
Print Assumptions public.
Print Assumptions image.
Print Assumptions halts.
