(** Exact observations at a nonempty residual. The test on the last
    head sees through metadata, but the actual evaluator pays for it. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact HeadPump.
From Bridge Require Observe.
From Live Require Suspend Probe.
From Peel Require Import Strip Charge.
From Peel Require Lookup Relay Value Prefix.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive action := Missing | Hold | Freeze (y:expr).
Definition view env n :=
  match read (erase env) n with
  | Some Absent=>Some Missing
  | Some Terminal=>Some Hold
  | Some (Forward _)=>None
  | None=>option_map Freeze (Suspend.peek (erase env) n)
  end.

Definition result_of a n t h m f : result expr :=
  match a with
  | Missing=>if (0<?m) && (1<=?f) then Reject UnknownConstant else Decline OutOfFuel
  | Hold=>if (0<?m) && (1<=?f) then Accept (call n t) else Decline OutOfFuel
  | Freeze y=>if (1<?m) && (1<=?f) && (S h<=?f)
              then Accept (instantiate_many y [t]) else Decline OutOfFuel
  end.
Definition report a n t beta :=
  match a with
  | Missing=>Probe.Known Observe.Fail
  | Hold=>Probe.Known (Observe.Hold n t)
  | Freeze y=>Probe.Pause beta y t
  end.

Theorem inspect env n t beta :
  Probe.inspect (erase env) (n::t) true beta=
  option_map (fun a=>report a n t beta) (view env n).
Proof.
  unfold Probe.inspect,Observe.inspect,Probe.extra,view.
  destruct (read (erase env) n) as [[| |u]|] eqn:viewed;try reflexivity.
  - destruct (Suspend.peek (erase env) n) as [y|] eqn:get;[|reflexivity].
    destruct (@Suspend.expose _ _ _ get) as [bad _]. congruence.
  - now destruct (Suspend.peek (erase env) n).
Qed.

Lemma ordinary env n a : view env n=Some a -> Relay.ordinary env n.
Proof.
  unfold view. destruct (read (erase env) n) as [[| |u]|] eqn:get;try discriminate.
  - intro. right. now apply Lookup.absent.
  - intro. apply (proj1 (Lookup.terminal env n)) in get.
    destruct (@HeadStep.held _ _ get) as (i & ty & hint & hit).
    left. now exists i,ty,hint,None.
  - destruct (Suspend.peek (erase env) n) as [y|] eqn:yes;[|discriminate].
    intro. exact (Prefix.named (proj1 (@Lookup.frozen env n y yes))).
Qed.

Section Rounds.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma last n a t m f : view env n=Some a -> safe t ->
  run m f (call n t)=result_of a n t (depth env n) m f.
Proof.
  unfold view. intros hit guard.
  change (call n t) with (start false (call n t)).
  destruct (read (erase env) n) as [[| |u]|] eqn:get;try discriminate.
  - injection hit as <-. apply Lookup.absent in get.
    destruct m as [|m];[reflexivity|]. cbn [run_whnf_rounds].
    rewrite (@miss mode env ps g n t f false get). now destruct f.
  - injection hit as <-. apply (proj1 (Lookup.terminal env n)) in get.
    destruct (@held env n get) as (i&ty&hint&found).
    destruct m as [|m];[reflexivity|]. cbn [run_whnf_rounds].
    rewrite (@first mode env ps g n i ty hint None found f false t guard). now destruct f.
  - destruct (Suspend.peek (erase env) n) as [y|] eqn:yes;[|discriminate].
    injection hit as <-. destruct (@Lookup.frozen env n y yes) as [v fr].
    exact (@Value.last mode env ps g false m f n y t (depth env n) v fr guard).
Qed.

Definition answer ds n t a m f :=
  if high env ds<=?f then result_of a n t (depth env n) (m-length ds) f
  else Decline OutOfFuel.

Theorem rounds w ds n t a m f x :
  path (erase env) w ds (n::t) -> view env n=Some a -> safe x ->
  run m f (wrap w x)=answer ds n (wrap t x) a m f.
Proof.
  intros route get guard. rewrite (@Prefix.safe_path mode env ps g _ _ _ _ route
    (@ordinary env n a get) m f x guard).
  change (wrap (n::t) x) with (call n (wrap t x)).
  unfold answer. now rewrite (@last n a _ _ _ get (safe_tail t guard)).
Qed.

(** Budget exhaustion can precede a genuinely unknown head.
    Never ask for its lookup or a grammar requirement on it. *)
Lemma spent m w ds : scan (erase env) m w=Some (ds,Spent) ->
  forall f x,safe x -> run m f (wrap w x)=Decline OutOfFuel.
Proof.
  induction m as [|m ih] in w,ds|-*;[reflexivity|].
  destruct w as [|k t];[discriminate|]. cbn [scan].
  destruct (read (erase env) k) as [[| |u]|] eqn:get;try discriminate.
  destruct (scan (erase env) m (u++t)) as [[es z]|] eqn:hit;[|discriminate].
  intros [= <- ->] f x guard. pose proof (@Lookup.forward env k u get) as body.
  change (wrap (k::t) x) with (call k (wrap t x)).
  destruct m as [|m].
  - destruct body as (i & ty & hint & j & b & a & found).
    change (call k (wrap t x)) with (start false (call k (wrap t x))).
    cbn [run_whnf_rounds]. rewrite (@first mode env ps g k i ty hint _ found f false _
      (safe_tail t guard)). now destruct f.
  - destruct (u++t) as [|n r] eqn:eq;[discriminate|].
    assert (seen:Relay.ordinary env n).
    { cbn [scan] in hit. destruct (read (erase env) n) as [[| |v]|] eqn:head;try discriminate.
      exact (Prefix.named (@Lookup.forward env n v head)). }
    rewrite (@Relay.next mode env ps g false (S m) f k _ u t x n r body eq seen guard
       : run _ _ (call k (wrap t x))=_).
    destruct (_ && _);[exact (ih _ es hit f x guard)|reflexivity].
Qed.
End Rounds.

Theorem public env ps g w ds n t a f x :
  path (erase env) w ds (n::t) -> view env n=Some a -> safe x -> core_supported env x=true ->
  whnf (S f) env ps g (wrap w x)=answer env ds n (wrap t x) a normal_whnf_rounds f.
Proof.
  intros route get guard ok. unfold whnf. rewrite HeadExact.supported,ok.
  exact (@rounds NormalReduction env ps g w ds n t a _ f x route get guard).
Qed.

Theorem timeout env ps g w ds fuel x :
  scan (erase env) normal_whnf_rounds w=Some (ds,Spent) -> safe x -> core_supported env x=true ->
  whnf fuel env ps g (wrap w x)=Decline OutOfFuel.
Proof.
  intros hit guard ok. destruct fuel as [|f];[reflexivity|].
  unfold whnf. rewrite HeadExact.supported,ok.
  exact (@spent NormalReduction env ps g _ w ds hit f x guard).
Qed.

Print Assumptions inspect.
Print Assumptions ordinary.
Print Assumptions last.
Print Assumptions rounds.
Print Assumptions spent.
Print Assumptions public.
Print Assumptions timeout.
