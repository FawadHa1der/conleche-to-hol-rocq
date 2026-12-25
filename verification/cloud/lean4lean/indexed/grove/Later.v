(** New declarations may change the environment. The two successful
    lookups suffice to preserve both budget cutoffs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Live Require Twins.
From Weave Require Pair Dispatch Iter Prefix.
From Weave Require Import Witness.
From Chord Require Action Execute.
From Grove Require Admit Erase Logical.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

From LeanPort Require Import SemanticModel DeclarativeTyping EnvDeclTheory.
From Joint Require Import Spectrum Unbounded MotiveDeclHistory PrefixMatchRead PrefixMatchBridge.
From Joint Require DLeafSimple.
From Grove Require Safe SelectorPublic SelectorMore SelectorLocal.
From Grove Require Import Eval.

Lemma active env t h w mode ps g f m x :
  Dispatch.installed b op b Iter.pass (Arrows.app t id) env ->
  Action.acts t h w -> Arrows.scoped 1 (Arrows.app t id) ->
  run_whnf_rounds m (step mode env ps g (Nat.pred f)) (call Twins.c (call Twins.z x))=
  if (w+2<=?m) && (h+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  intros rows [pos action] sc. destruct (action id) as (z&tr&tail).
  rewrite (@Dispatch.rounds b op b Iter.pass (Arrows.app t id) _ mode ps g rows m f h _ x tr sc).
  unfold Dispatch.dispatch. destruct m as [|[|m]].
  - rewrite (proj2 (Nat.leb_gt (w+2) 0) ltac:(lia)). now destruct (2<=?f).
  - rewrite (proj2 (Nat.leb_gt (w+2) 1) ltac:(lia)). now destruct (2<=?f).
  - rewrite Execute.choose. destruct (Nat.leb_spec (h+3) f) as [le|lt].
    + rewrite (proj2 (Nat.leb_le 2 f) ltac:(lia)),andb_true_r.
      assert (fuel:h+2<=Nat.pred f) by lia.
      rewrite (proj2 (Nat.leb_le _ _) fuel). cbn [bind].
      pose proof (@Execute.finish mode env ps g x z h w _ m (proj1 rows) fuel pos tail) as done.
      replace (w+2) with (S (S w)) by lia. exact done.
    + rewrite andb_false_r,(proj2 (Nat.leb_gt (h+2) (Nat.pred f)) ltac:(lia)).
      now destruct (2<=?f).
Qed.

Lemma silent env x h mode ps g f m p :
  Dispatch.installed b op b Iter.pass (top x) env ->
  Prefix.trace h (body (top x)) (body id) ->
  run_whnf_rounds m (step mode env ps g (Nat.pred f)) (Pair.query p)=
    if (2<=?m) && (h+2<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  intros rows tr. unfold Pair.query.
  rewrite (@Dispatch.rounds b op b Iter.pass (top x) _ mode ps g
    rows m f h _ (body p) tr (Admit.scope x)).
  unfold Dispatch.dispatch. destruct m as [|[|m]];try now destruct (2<=?f).
  change (Dispatch.decision b Iter.pass h (body id) (Nat.pred f) (body p)) with
    (if h+1<=?Nat.pred f then Accept (WhnfDone (body id)) else Decline OutOfFuel).
  destruct (Nat.leb_spec 2 f),(Nat.leb_spec (h+1) (Nat.pred f)),(Nat.leb_spec (h+2) f);
    try lia;reflexivity.
Qed.

Section Later.
Context {x:input} {fuel:nat} {rs:list input_decl} {out:environment}
  (run:check_declarations fuel (table x) rs=Accept out).

Theorem evaluate mode ps g f m p :
  run_whnf_rounds m (step mode out ps g (Nat.pred f)) (Pair.query p)=
    if (rounds x<=?m) && (depth x<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  pose proof (@Dispatch.later b op b Iter.pass (top x) _ _ _ _
    (Pair.installed b op b Iter.pass (top x)) run) as rows.
  unfold rounds,depth. pose proof (Erase.cases x) as result.
  destruct (Erase.cost x) as [h|h].
  - destruct result as [no tr]. rewrite no. exact (@silent out x h mode ps g f m p rows tr).
  - exact (@active out (term x) h (uses x) mode ps g f m (body p) rows result (Admit.scope x)).
Qed.

Theorem method mode ps g f p :
  whnf_method (checker_mode mode f out ps) g (Pair.query p)=
    whnf_method (checker_mode mode f (table x) ps) g (Pair.query p).
Proof.
  destruct f as [|f];[reflexivity|].
  rewrite Eval.method. exact (evaluate mode ps g (S f) (whnf_round_limit mode) p).
Qed.

Theorem semantic :
  certifiable out ->
  exists ts F,certified out ts F /\ ~collapsed F /\
    (forall U u,vlevel_wf U u -> (equal_selectors F U u <-> ceiling u=Some 0)) /\
    (forall G p,Arrows.typed (DLeafSimple.compatible bit) G p b -> Safe.answer F G p).
Proof.
  intros (ts&F&cert). destruct (Safe.state x) as (tr&E&old).
  destruct (SelectorPublic.public old run (parsed cert) (history cert))
    as (_&proper&spec&extra&_&_&steps).
  destruct (SelectorMore.route (VEnvDeclsWF_to_VEnvWF (history old)) steps) as [_ [ext _]].
  exists ts,F. split;[assumption|]. split;[assumption|]. split;[assumption|].
  intros G p ty. exact (VEnvOrdered_preserve_VIsDefEq ext
    (proj2 (@Safe.reflects x tr E G p old) ty)).
Qed.

Theorem gate tr E : certified (table x) tr E ->
  (certifiable out <-> exists extra,scan (firstn (length rs) out)=Some extra /\
    SelectorLocal.obligations E extra).
Proof. intro old. exact (SelectorLocal.local_iff old run). Qed.
End Later.

Print Assumptions active.
Print Assumptions silent.
Print Assumptions evaluate.
Print Assumptions method.
Print Assumptions semantic.
Print Assumptions gate.
