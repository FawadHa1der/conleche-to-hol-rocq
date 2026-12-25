(** Arbitrarily many installed application frames, one arbitrary inner
    lambda and an open or closed input. Rounds measure the number of
    definitions plus one. Depth measures local evaluation and a fixed
    threshold for the first frame. No typing or termination premise. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require BottomRawInfer.
From Front Require Import HeadStep.
From Least Require DomainRun.
From Weave Require PendingLocal Frame ChainSkip.
From Weave Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition depth (ys:list item) fuel:=match ys with []=>true | _=>3<=?fuel end.

Lemma supported env ys n p : core_supported env (query ys n p)=true.
Proof.
  induction ys as [|y ys ih].
  - exact (BottomRawInfer.support env p).
  - exact ih.
Qed.

Lemma accumulated a t p g d xs :
  slots g d -> Arrows.scoped d p -> Arrows.scoped 1 t -> Frame.closed xs ->
  program g (body (Frame.feed (DomainRun.applied a t p) xs)).
Proof.
  intros sg sp st sc. exists d,bottom,(Frame.feed (DomainRun.applied a t p) xs).
  split;[assumption|]. split;[|reflexivity].
  apply Frame.scope;[|assumption].
  exact (conj (@Frame.scope_more t 1 (S d) ltac:(lia) st) sp).
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context)
  (n:name) (a b:Arrows.tree) (t p:tm Arrows.tree) (ys:list item) (d:nat).
Local Abbreviation out xs:=(body (Frame.feed (DomainRun.applied a t p) xs)).
Local Abbreviation ok:=(hit env n a b t).
Local Abbreviation entries:=(Forall (installed env) ys).
Local Abbreviation valid:=(Forall closed ys).

Lemma transfer m f xs target qs :
  ok -> entries -> valid -> slots g d -> Arrows.scoped d p -> Arrows.scoped 1 t ->
  Frame.closed xs ->
  run_whnf_rounds m (step mode env ps g f) (core_apps (query ys n p) (map body xs))=
  if (S (S (length ys))<=?m) && depth ys (S f) then
    whnf (S f) target qs g (out (pending ys++xs)) else Decline OutOfFuel.
Proof.
  intros found rows all sg sp st sc.
  induction ys as [|y zs ih] in m,xs,rows,all,sc|-*.
  - rewrite andb_true_r.
    exact (@PendingLocal.rounds mode env ps g n a b t p xs m f target qs found
      (@accumulated a t p g d xs sg sp st sc)).
  - destruct m as [|m];[reflexivity|].
    rewrite (@ChainSkip.skip mode env ps g y zs n a b t p xs m f found rows (Forall_inv all)).
    assert (more:Frame.closed (args y++xs)) by
      (apply Forall_app;exact (conj (Forall_inv all) sc)).
    rewrite (ih m _ (Forall_inv_tail rows) (Forall_inv_tail all) more),push,<-app_assoc.
    change (S (S (length (y::zs)))<=?S m) with (S (S (length zs))<=?m).
    change (depth (y::zs) (S f)) with (2<=?f).
    destruct f as [|[|f]];[now rewrite andb_false_r|now rewrite andb_false_r|].
    assert (yes:depth zs (S (S (S f)))=true) by now destruct zs.
    now rewrite yes.
Qed.

Theorem rounds m f target qs :
  ok -> entries -> valid -> slots g d -> Arrows.scoped d p -> Arrows.scoped 1 t ->
  run_whnf_rounds m (step mode env ps g f) (query ys n p)=
  if (S (S (length ys))<=?m) && depth ys (S f) then
    whnf (S f) target qs g (out (pending ys)) else Decline OutOfFuel.
Proof.
  intros found rows all sg sp st.
  pose proof (@transfer m f [] target qs found rows all sg sp st (Forall_nil _)) as eq.
  now rewrite app_nil_r in eq.
Qed.

Theorem method fuel target qs :
  ok -> entries -> valid -> slots g d -> Arrows.scoped d p -> Arrows.scoped 1 t ->
  whnf_method (checker_mode mode fuel env ps) g (query ys n p)=
  if (S (S (length ys))<=?whnf_round_limit mode) && depth ys fuel then
    whnf fuel target qs g (out (pending ys)) else Decline OutOfFuel.
Proof.
  destruct fuel as [|f].
  - now destruct ((_<=?_) && _).
  - exact (@rounds (whnf_round_limit mode) f target qs).
Qed.
End Run.

Theorem public env ps g n a b t p ys d fuel target qs :
  hit env n a b t -> Forall (installed env) ys -> Forall closed ys ->
  slots g d -> Arrows.scoped d p -> Arrows.scoped 1 t ->
  whnf fuel env ps g (query ys n p)=
  if (S (S (length ys))<=?whnf_round_limit NormalReduction) && depth ys fuel then
    whnf fuel target qs g (body (Frame.feed (DomainRun.applied a t p) (pending ys)))
  else Decline OutOfFuel.
Proof.
  intros found rows all sg sp st.
  rewrite <-(@method NormalReduction env ps g n a b t p ys d fuel target qs found rows all sg sp st).
  destruct fuel as [|f];[reflexivity|]. unfold whnf,checker. now rewrite supported.
Qed.

Print Assumptions supported.
Print Assumptions accumulated.
Print Assumptions transfer.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
