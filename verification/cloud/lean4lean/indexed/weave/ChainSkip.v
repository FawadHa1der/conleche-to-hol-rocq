(** Remove one outer named frame at an exact cost of one round.
    At least three units of depth (including entry) are needed to
    get through it. Further frames reuse the same depth. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView.
From Front Require Import HeadStep.
From Bridge Require Bare.
From Least Require Domain.
From Weave Require Pending Frame ChainBatch.
From Weave Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma safe n ys k p : Bare.hook n (query ys k p)=false.
Proof. now destruct ys. Qed.

Lemma head env ys n a b t p : hit env n a b t -> Forall (installed env) ys ->
  exists k u v r x, query ys n p=call k x /\ hit env k u v r /\ Bare.hook k x=false.
Proof.
  intros ok rows. destruct ys as [|y ys].
  - exists n,a,b,t,(body p). repeat split;[assumption|now destruct p].
  - exists (key y),(dom y),(cod y),(Frame.frame (args y)),(query ys n p).
    split;[reflexivity|]. split;[exact (Forall_inv rows)|apply safe].
Qed.

Section Step.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).

Lemma replay d xs n a b t x ys m f :
  Frame.closed xs -> hit env n a b t -> Bare.hook n x=false ->
  run_whnf_rounds m (step mode env ps g f)
    (core_apps (Domain.value d (Frame.frame xs)) (call n x::map body ys))=
  if 2<=?f then run_whnf_rounds m (step mode env ps g f)
    (core_apps (call n x) (map body (xs++ys))) else Decline OutOfFuel.
Proof.
  intros sc ok clear. destruct m as [|m];[now destruct (2<=?f)|].
  cbn [run_whnf_rounds]. rewrite (@ChainBatch.pass mode env ps g d xs n a b t x ys f sc ok clear).
  destruct f as [|[|f]];[reflexivity|reflexivity|].
  pose proof (@Pending.delta mode env ps g n n (paint (arr a b)) HintOpaque
    (Domain.value a t) (S f) x (map body (xs++ys)) ok clear) as eq.
  change (core_apps (EConst n []) (x::map body (xs++ys))) with
    (core_apps (call n x) (map body (xs++ys))) in eq. now rewrite eq.
Qed.

Theorem skip y ys n a b t p xs m f : hit env n a b t ->
  Forall (installed env) (y::ys) -> closed y ->
  run_whnf_rounds (S m) (step mode env ps g f)
    (core_apps (query (y::ys) n p) (map body xs))=
  if 2<=?f then run_whnf_rounds m (step mode env ps g f)
    (core_apps (query ys n p) (map body (args y++xs))) else Decline OutOfFuel.
Proof.
  intros ok rows sc. destruct (@head env ys n a b t p ok (Forall_inv_tail rows))
    as (k&u&v&r&x&eq&found&clear).
  change (core_apps (query (y::ys) n p) (map body xs)) with
    (core_apps (EConst (key y) []) (query ys n p::map body xs)).
  cbn [run_whnf_rounds]. destruct f as [|f];[now rewrite Pending.spent|].
  rewrite (@Pending.delta mode env ps g (key y) (key y) (paint (arr (dom y) (cod y)))
    HintOpaque (Domain.value (dom y) (Frame.frame (args y))) f _ _
      (Forall_inv rows) (safe (key y) ys n p)),eq.
  exact (@replay (dom y) (args y) k u v r x xs m (S f) sc found clear).
Qed.
End Step.

Print Assumptions safe.
Print Assumptions head.
Print Assumptions replay.
Print Assumptions skip.
