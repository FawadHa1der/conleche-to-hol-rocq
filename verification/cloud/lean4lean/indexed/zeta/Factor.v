(** Split the table that supplies costs from the table that runs
    the continuation. No assumptions on the payload or residual. *)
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

From Peel Require Pending.
From Zeta Require Sweep Head.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (plan:environment).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Definition jump ds m f y alarm :=
  match alarm with
  | Some i=>Prefix.interrupt plan ds m f i
  | None=>match ds with
    | []=>run m f y
    | _::_=>if (1<=?f) && (prior plan ds<=?f)
             then run (m-length ds) f (Pending.defer (final_depth plan ds) y)
             else Decline OutOfFuel
    end
  end.

Lemma tick k j ds m f y a :
  jump (k::j::ds) (S m) f y (option_map S a)=
  if enter false f then
    if depth plan k+2<=?f then jump (j::ds) m f y a else Decline OutOfFuel
  else Decline OutOfFuel.
Proof.
  destruct a as [i|];unfold jump,Prefix.interrupt;cbn [option_map firstn high length Nat.sub].
  - rewrite Prefix.maximum. change (S i<?S m) with (i<?m).
    change (enter false f) with (1<=?f). now destruct (1<=?f),(i<?m),(depth plan k+2<=?f).
  - rewrite shorter,final_more,Prefix.maximum.
    change (enter false f) with (1<=?f). now destruct (1<=?f),(depth plan k+2<=?f).
Qed.

Lemma no_round ds f y a : jump ds 0 f y a=Decline OutOfFuel.
Proof.
  destruct a as [i|];unfold jump,Prefix.interrupt;[now destruct i|].
  destruct ds as [|k ds];[reflexivity|]. now destruct (_ && _).
Qed.

End Run.

Section Analysis.
Variables (limit:nat) (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation plan := (Sweep.table limit env).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Theorem raw w ds r : path (erase plan) w ds r ->
  forall m f x,run m f (wrap w x)=
  jump mode env ps g plan ds m f (wrap r x) (Bare.trip (erase plan) x w ds Spent).
Proof.
  induction 1 as [v|k t u ds r get sub ih];intros m f x;[reflexivity|].
  destruct m as [|m];[now rewrite no_round|].
  cbn [Bare.trip tl]. rewrite get.
  pose proof (@Lookup.forward plan k u get) as body.
  change (wrap (k::t) x) with (call k (wrap t x)).
  destruct ds as [|j ds].
  - inversion sub;subst. destruct body as (i & ty & hint & v & b & a & hit).
    rewrite (@Head.enter_body mode env ps g limit k i ty hint v b a _ m f _ hit).
    destruct (Bare.hook k (wrap t x)).
    + unfold jump,Prefix.interrupt. now destruct f.
    + cbn [Bare.trip option_map]. unfold jump. rewrite join. cbn [length Nat.sub].
      rewrite Nat.sub_0_r. destruct f as [|f];[reflexivity|].
      exact (@Pending.replace mode env ps g m (S f) v b a _ _ _).
  - destruct (u++t) as [|i tail] eqn:next;[inversion sub|].
    assert (seen:Relay.ordinary env i).
    { inversion sub as [|l vs v rest e hd];subst.
      exact (@Head.available limit env _ _ _ (@Lookup.forward plan _ _ hd)). }
    rewrite (@Head.forward mode env ps g limit k _ u t x i tail m f body next seen).
    destruct (Bare.hook k (wrap t x)).
    + unfold jump,Prefix.interrupt. now destruct f.
    + rewrite tick. change (call i (wrap tail x)) with (wrap (i::tail) x).
      now rewrite ih.
Qed.
End Analysis.

Print Assumptions tick.
Print Assumptions no_round.
Print Assumptions raw.
