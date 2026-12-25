(** Stop a tagged expansion at any nonempty word whose first name is
    missing or ordinary. A callback on the prefix pays only for the
    relays strictly before the callback. A callback at the residual
    is left to the original checker. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact HeadPump.
From Bridge Require Bare.
From Depth Require Budget.
From Peel Require Import Strip Charge.
From Peel Require Lookup Relay.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma named env n h y : binds env n h y -> Relay.ordinary env n.
Proof.
  intros (i & ty & hint & j & b & a & hit). left.
  unfold Budget.named. repeat eexists;exact hit.
Qed.
Lemma first env k t ds n r : path (erase env) (k::t) ds (n::r) ->
  Relay.ordinary env n -> Relay.ordinary env k.
Proof.
  intros route endp. inversion route as [|j u v vs s get];subst;[assumption|].
  exact (named (@Lookup.forward _ _ _ get)).
Qed.

Definition interrupt env ds m f i : result expr :=
  if (i<?m) && (1<=?f) && (high env (firstn i ds)<=?f)
  then Decline UnsupportedExpression else Decline OutOfFuel.

Lemma maximum a b f : (Nat.max a b<=?f)=((a<=?f) && (b<=?f)).
Proof. apply Bool.eq_true_iff_eq. rewrite andb_true_iff,!Nat.leb_le. lia. Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).
Definition resume ds m f y (alarm:option nat) :=
  match alarm with
  | Some i=>interrupt env ds m f i
  | None=>if high env ds<=?f then run (m-length ds) f y else Decline OutOfFuel
  end.

Lemma tick k ds m f y a :
  resume (k::ds) (S m) f y (option_map S a)=
  if depth env k+2<=?f then resume ds m f y a else Decline OutOfFuel.
Proof.
  destruct a as [i|];unfold resume,interrupt;cbn [option_map firstn high length Nat.sub].
  - rewrite maximum. change (S i<?S m) with (i<?m).
    now destruct (depth env k+2<=?f),(i<?m),(1<=?f).
  - rewrite maximum. now destruct (depth env k+2<=?f).
Qed.

Theorem raw w ds n r : path (erase env) w ds (n::r) -> Relay.ordinary env n ->
  forall m f x,run m f (wrap w x)=
  resume ds m f (wrap (n::r) x) (Bare.trip (erase env) x w ds Spent).
Proof.
  intro route. remember (n::r) as stop eqn:eq.
  induction route as [w|k t u ds stop get sub ih];subst;intros endp m f x.
  - unfold resume. cbn [Bare.trip high length]. now rewrite Nat.sub_0_r.
  - change (wrap (k::t) x) with (call k (wrap t x)).
    cbn [Bare.trip tl]. rewrite get.
    destruct m as [|m].
    + unfold resume,interrupt. destruct (Bare.hook _ _);[reflexivity|].
      destruct (Bare.trip _ _ _ _ _);[reflexivity|]. now destruct (high _ _<=?_).
    + destruct (u++t) as [|j tail] eqn:next.
      { inversion sub. }
      pose proof (@first env j tail ds n r sub endp) as found.
      rewrite (@Relay.raw mode env ps g false m f k (depth env k) u t x j tail
        (@Lookup.forward _ _ _ get) next found
        :run (S m) f (call k (wrap t x))=_).
      destruct (Bare.hook k (wrap t x)).
      * unfold resume,interrupt. cbn [firstn high]. now destruct f.
      * rewrite tick. change (call j (wrap tail x)) with (wrap (j::tail) x).
        rewrite (ih eq_refl endp m f x).
        destruct (Nat.leb_spec (depth env k+2) f);[|now destruct (enter false f)].
        unfold enter. now rewrite (proj2 (Nat.leb_le 1 f) ltac:(lia)).
Qed.

Corollary safe_path w ds n r : path (erase env) w ds (n::r) -> Relay.ordinary env n ->
  forall m f x,safe x -> run m f (wrap w x)=
    if high env ds<=?f then run (m-length ds) f (wrap (n::r) x) else Decline OutOfFuel.
Proof.
  intros route found m f x guard. rewrite (@raw _ _ _ _ route found m f x),
    (@Bare.no_hooks _ _ _ _ _ guard). reflexivity.
Qed.
End Run.

Print Assumptions named.
Print Assumptions first.
Print Assumptions maximum.
Print Assumptions tick.
Print Assumptions raw.
Print Assumptions safe_path.
