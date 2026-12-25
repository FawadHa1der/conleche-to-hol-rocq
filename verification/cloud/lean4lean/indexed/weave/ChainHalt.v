(** The finite round limit is the only extra obstruction to halting.
    Repeated use of the same row is allowed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowMachine BottomView.
From Joint Require BottomRawInfer.
From Least Require DomainRun.
From Weave Require Run Frame ChainRun.
From Weave Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Section Chain.
Variables (env:environment) (ps:list name) (g:context)
  (n:name) (a b:Arrows.tree) (t p:tm Arrows.tree) (ys:list item).
Hypotheses (found:hit env n a b t) (rows:Forall (installed env) ys)
  (all:Forall closed ys) (st:Arrows.scoped 1 t) (sp:Arrows.scoped 0 p).

Theorem method mode :
  ((exists f y,whnf_method (checker_mode mode f env ps) g (query ys n p)=Accept y) <->
    S (S (length ys))<=whnf_round_limit mode /\
    wh_halts (Arrows.sub 0 (forget p) (forget (Frame.feed t (pending ys))))).
Proof.
  assert (sg:slots g 0) by (intros i lt;lia).
  pose proof (closed_pending all) as sc.
  pose proof (@ChainRun.accumulated a t p g 0 (pending ys) sg sp st sc) as pg.
  pose proof (@ChainRun.method mode env ps g n a b t p ys 0) as law.
  rewrite <-(@Frame.halts a t p (pending ys) [] [] g st sp sc).
  split.
  - intros (f&y&run). rewrite (law f [] [] found rows all sg sp st) in run.
    destruct (Nat.leb_spec (S (S (length ys))) (whnf_round_limit mode));[|discriminate].
    destruct (ChainRun.depth ys f);[split;[assumption|now exists f,y]|discriminate].
  - intros [room [f [y run]]].
    destruct (proj1 (@Run.eventual [] [] g _ y 3 pg (BottomRawInfer.support _ _))
      (ex_intro _ f run)) as (h&le&yes).
    exists h,y. rewrite (law h [] [] found rows all sg sp st),(proj2 (Nat.leb_le _ _) room).
    assert (deep:ChainRun.depth ys h=true) by (destruct ys;[reflexivity|now apply Nat.leb_le]).
    now rewrite deep.
Qed.

Theorem halts :
  ((exists f y,whnf f env ps g (query ys n p)=Accept y) <->
    S (S (length ys))<=whnf_round_limit NormalReduction /\
    wh_halts (Arrows.sub 0 (forget p) (forget (Frame.feed t (pending ys))))).
Proof.
  rewrite <-(method NormalReduction).
  assert (eq:forall f, whnf f env ps g (query ys n p)=
    whnf_method (checker_mode NormalReduction f env ps) g (query ys n p)).
  { intros [|f];[reflexivity|]. unfold whnf,checker. now rewrite ChainRun.supported. }
  split;intros (f&y&yes);exists f,y;now rewrite eq in *.
Qed.
End Chain.

Print Assumptions method.
Print Assumptions halts.
