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
From Joint Require StreamRead.

(** Successful recognition in an arbitrary table pins exactly the
    lookups used by the evaluator. No condition on unrelated names. *)
Section Slice.
Variables (a:Arrows.tree) (env:environment) (count:nat) (gs:graph).
Hypothesis parse:StreamRead.accept a env count=Some gs.

Lemma steps mode ps g f w x : below (length gs) w ->
  leads mode env ps g a f (calls w x) (pay (scores gs) w) x.
Proof.
  intro vis. destruct (proj1 (@StreamRead.slice a env count gs) parse) as (_ & ok & found).
  apply word_cost;[now apply prefix|now rewrite scores_length].
Qed.

Theorem method mode ps g w x f :
   below (length gs) w -> program g x ->
  whnf_method (checker_mode mode (S f) env ps) g (calls w x)=
    answer env ps g x (pay (scores gs) w) (whnf_round_limit mode) f.
Proof.
  intros vis pg.
  exact (eq_trans (@steps mode ps g f w x vis false (whnf_round_limit mode))
    (@skipped mode _ ps g a _ _ f _ pg)).
Qed.
Theorem public ps g w t f :
   below (length gs) w -> program g (body t) ->
  whnf (S f) env ps g (calls w (body t))=
    answer env ps g (body t) (pay (scores gs) w) normal_whnf_rounds f.
Proof.
  intros vis pg. unfold whnf. rewrite supported.
  exact (@method NormalReduction ps g w _ f vis pg).
Qed.

Theorem image mode ps g w x y :
   below (length gs) w -> program g x ->
  (returns mode env ps g (calls w x) y <->
   room mode gs w /\ PolicyImage.image x y).
Proof.
  intros vis pg. unfold room. split.
  - intros [[|f] eq];[discriminate|]. rewrite (@method mode ps g _ _ f vis pg) in eq.
    unfold answer in eq. destruct ((_<=?_) && (_<?_)) eqn:e;[|discriminate].
    apply andb_true_iff in e as [_ r]. split;[now apply Nat.ltb_lt|].
    exact (PolicyImage.sound pg eq).
  - intros [fits [path normal]].
    destruct (count_path path) as [n steps]. exists (S (n+2)).
    rewrite (@method mode ps g _ _ _ vis pg).
    assert (enough:need (pay (scores gs) w)<=n+2)
      by (destruct (pay (scores gs) w) as [|[|d]];cbn [need];lia).
    unfold answer. rewrite (proj2 (Nat.leb_le _ _) enough),(proj2 (Nat.ltb_lt _ _) fits).
    apply (core_complete _ _ pg steps normal). destruct (pay (scores gs) w);lia.
Qed.

Theorem halts mode ps g w t :
   below (length gs) w -> program g (body t) ->
  ((exists y,returns mode env ps g (calls w (body t)) y) <->
   room mode gs w /\ WeakHead.wh_halts (forget t)).
Proof.
  intros vis pg.
  pose proof (@PolicyTrace.reaches BottomWorld.bottom t) as eq. unfold body in *.
  rewrite <-eq. split.
  - intros [y ret]. apply (@image mode ps g _ _ y vis pg) in ret.
    split;[tauto|exists y;tauto].
  - intros [fits [y hit]]. exists y. apply (@image mode ps g _ _ y vis pg). auto.
Qed.

End Slice.

Print Assumptions steps.
Print Assumptions method.
Print Assumptions public.
Print Assumptions image.
Print Assumptions halts.
