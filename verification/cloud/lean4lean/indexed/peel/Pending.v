(** Exact residual execution for arbitrary raw payloads and endpoints.
    Restore the original depth only up to the last relay. Keep that
    relay's beta redex, including its metadata charge, in the residual. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy.
From Front Require Import HeadScan HeadStep HeadPath.
From Bridge Require Bare.
From Live Require Metadata.
From Peel Require Import Strip Charge.
From Peel Require Lookup Relay Prefix.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition defer h x :=
  EApp (ELam NameAnon BDefault (EBVar 0) (Metadata.layers h (wrap [] (EBVar 0)))) x.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma replace m f j b a h u t :
  run m f (EApp (ELam j b a (Metadata.layers h (wrap u (EBVar 0)))) t)=
  run m f (defer h (wrap u t)).
Proof.
  destruct m as [|m];[reflexivity|]. cbn [run_whnf_rounds].
  unfold step,whnf_round_step,defer. rewrite Relay.inside.
  rewrite (@Relay.inside mode env ps g f NameAnon BDefault (EBVar 0) h [] (wrap u t)).
  reflexivity.
Qed.

Definition jump ds m f y alarm :=
  match alarm with
  | Some i=>Prefix.interrupt env ds m f i
  | None=>match ds with
    | []=>run m f y
    | _::_=>if (1<=?f) && (prior env ds<=?f)
             then run (m-length ds) f (defer (final_depth env ds) y)
             else Decline OutOfFuel
    end
  end.

Lemma tick k j ds m f y a :
  jump (k::j::ds) (S m) f y (option_map S a)=
  if enter false f then
    if depth env k+2<=?f then jump (j::ds) m f y a else Decline OutOfFuel
  else Decline OutOfFuel.
Proof.
  destruct a as [i|];unfold jump,Prefix.interrupt;cbn [option_map firstn high length Nat.sub].
  - rewrite Prefix.maximum. change (S i<?S m) with (i<?m).
    change (enter false f) with (1<=?f). now destruct (1<=?f),(i<?m),(depth env k+2<=?f).
  - rewrite shorter,final_more,Prefix.maximum.
    change (enter false f) with (1<=?f). now destruct (1<=?f),(depth env k+2<=?f).
Qed.

Lemma no_round ds f y a : jump ds 0 f y a=Decline OutOfFuel.
Proof.
  destruct a as [i|];unfold jump,Prefix.interrupt;[now destruct i|].
  destruct ds as [|k ds];[reflexivity|]. now destruct (_ && _).
Qed.

Theorem raw w ds r : path (erase env) w ds r ->
  forall m f x,run m f (wrap w x)=
  jump ds m f (wrap r x) (Bare.trip (erase env) x w ds Spent).
Proof.
  induction 1 as [v|k t u ds r get sub ih];intros m f x;[reflexivity|].
  destruct m as [|m];[now rewrite no_round|].
  cbn [Bare.trip tl]. rewrite get.
  pose proof (@Lookup.forward env k u get) as body.
  change (wrap (k::t) x) with (call k (wrap t x)).
  destruct ds as [|j ds].
  - inversion sub;subst. destruct body as (i & ty & hint & v & b & a & hit).
    change (call k (wrap t x)) with (start false (call k (wrap t x))).
    cbn [run_whnf_rounds]. rewrite (@Bare.initial mode env ps g k i ty hint _ hit f false (wrap t x)).
    destruct (Bare.hook k (wrap t x)).
    + unfold jump,Prefix.interrupt. now destruct f.
    + cbn [Bare.trip option_map]. unfold jump. rewrite join. cbn [length Nat.sub].
      rewrite Nat.sub_0_r. destruct f as [|f];[reflexivity|].
      exact (@replace m (S f) v b a _ _ _).
  - destruct (u++t) as [|i tail] eqn:next;[inversion sub|].
    assert (seen:Relay.ordinary env i).
    { inversion sub as [|l vs v rest e head];subst.
      exact (Prefix.named (@Lookup.forward env _ _ head)). }
    rewrite (@Relay.raw mode env ps g false m f k _ u t x i tail body next seen
      : run _ _ (call k (wrap t x))=_).
    destruct (Bare.hook k (wrap t x)).
    + unfold jump,Prefix.interrupt. now destruct f.
    + rewrite tick. change (call i (wrap tail x)) with (wrap (i::tail) x).
      now rewrite ih.
Qed.
End Run.

Print Assumptions replace.
Print Assumptions tick.
Print Assumptions no_round.
Print Assumptions raw.
