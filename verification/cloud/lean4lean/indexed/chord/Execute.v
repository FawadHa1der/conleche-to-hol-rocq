(** Exact execution of every measured action on the original pair.
    One common depth suffices even when later calls carry larger terms. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Live Require Twins.
From Least Require Domain.
From Weave Require Pair Dispatch Iter Prefix Stretch Walk.
From Weave Require Import Witness.
From Chord Require Triple Growth Rank.
From Chord Require Import Action.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma finish mode env ps g x z h w f m :
  hit env -> h+2<=f -> 1<=w -> skips z id h (w-1) ->
  run mode env ps g x f m z=
    if w<=?m then Accept (body id) else Decline OutOfFuel.
Proof.
  intros ok le pos tail. rewrite tail by assumption.
  destruct (Nat.leb_spec w m).
  - replace (m-(w-1)) with (S (m-w)) by lia.
    unfold run. cbn [run_whnf_rounds].
    change (Walk.state x id) with (Stretch.open_at x (body id)).
    now rewrite (@Stretch.last mode env ps g x f ltac:(lia)).
  - replace (m-(w-1)) with 0 by lia. reflexivity.
Qed.

Lemma choose h y f x :
  Dispatch.decision b Iter.pass h (body (Arrows.app (var 0) y)) f x=
  if h+2<=?f then Accept (WhnfContinue (Walk.state x y)) else Decline OutOfFuel.
Proof. exact (@Dispatch.neutral b Iter.pass h f x [body y]). Qed.

Definition install t:=Pair.rows b op b Iter.pass t.

Theorem rounds t h w mode ps g f m x :
  acts t h w -> Arrows.scoped 1 (Arrows.app t id) ->
  run_whnf_rounds m (step mode (install (Arrows.app t id)) ps g (Nat.pred f)) (call Twins.c (call Twins.z x))=
  if (w+2<=?m) && (h+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  intros [pos action] sc. destruct (action id) as (z&tr&tail).
  pose proof (Pair.installed b op b Iter.pass (Arrows.app t id)) as rows.
  unfold install. rewrite (@Dispatch.rounds b op b Iter.pass (Arrows.app t id) _ mode ps g rows m f h _ x tr sc).
  unfold Dispatch.dispatch. destruct m as [|[|m]].
  - rewrite (proj2 (Nat.leb_gt (w+2) 0) ltac:(lia)). now destruct (2<=?f).
  - rewrite (proj2 (Nat.leb_gt (w+2) 1) ltac:(lia)). now destruct (2<=?f).
  - rewrite choose. destruct (Nat.leb_spec (h+3) f) as [le|lt].
    + rewrite (proj2 (Nat.leb_le 2 f) ltac:(lia)),andb_true_r.
      assert (fuel:h+2<=Nat.pred f) by lia.
      rewrite (proj2 (Nat.leb_le _ _) fuel). cbn [bind].
      pose proof (@finish mode (install (Arrows.app t id)) ps g x z h w _ m (proj1 rows) fuel pos tail) as done.
      replace (w+2) with (S (S w)) by lia. exact done.
    + rewrite andb_false_r,(proj2 (Nat.leb_gt (h+2) (Nat.pred f)) ltac:(lia)).
      now destruct (2<=?f).
Qed.

Definition depth i j:=S (Growth.sum j i)+3.
Definition table i j k:=install (Triple.top i j k).

Theorem method i j k mode ps g f p : 1<=k ->
  whnf_method (checker_mode mode f (table i j k) ps) g (Pair.query p)=
  if (Rank.count i j k<=?whnf_round_limit mode) && (depth i j<=?f)
  then Accept (body id) else Decline OutOfFuel.
Proof.
  intro pos. destruct f as [|f].
  - unfold depth. rewrite (proj2 (Nat.leb_gt (S (Growth.sum j i)+3) 0) ltac:(lia)),andb_false_r. reflexivity.
  - exact (@rounds _ _ _ mode ps g (S f) (whnf_round_limit mode) (body p)
      (@Growth.apply_to_variable i j k pos) (Triple.scope i j k)).
Qed.

Theorem public i j k ps g f p : 1<=k ->
  whnf f (table i j k) ps g (Pair.query p)=
  if (Rank.count i j k<=?whnf_round_limit NormalReduction) && (depth i j<=?f)
  then Accept (body id) else Decline OutOfFuel.
Proof.
  intro pos. rewrite <-(@method i j k NormalReduction ps g f p pos).
  destruct f as [|f];[reflexivity|]. change (Pair.query p) with (HeadScan.wrap [Twins.c;Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Print Assumptions finish.
Print Assumptions choose.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
