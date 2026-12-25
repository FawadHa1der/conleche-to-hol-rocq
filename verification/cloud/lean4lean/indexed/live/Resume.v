(** Resume LeanPort after any number of forwarding steps. No premise
    on the syntax, type or behavior of the remaining continuation. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadResult HeadDecision HeadExact.
From Bridge Require Import Bare.
From Bridge Require Alarm CostTable Chronology.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

(** The first call needs one predecessor level unless we arrive
    through a pending beta step. All later calls need two. *)
Definition paid (p:bool) d f :=
  match d with 0=>true | 1=>enter p f | _=>enter true f end.
Definition alarm_response p m f i : result expr :=
  if (i<?m) && enter (gate p i) f then Decline UnsupportedExpression else Decline OutOfFuel.

Section Jump.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).
Definition jump p m f d r x (alarm:option nat) :=
  match alarm with
  | Some i=>alarm_response p m f i
  | None=>if paid p d f then run (m-d) f (start (gate p d) (wrap r x))
          else Decline OutOfFuel
  end.

Lemma tick p m f d r x a :
  jump p (S m) f (S d) r x (option_map S a)=
  if enter p f then jump true m f d r x a else Decline OutOfFuel.
Proof.
  unfold jump,alarm_response. destruct a as [i|].
  - cbn [option_map gate]. destruct i,p,f as [|[|f]];cbn [gate enter];now rewrite ?andb_false_r.
  - cbn [option_map Nat.sub]. destruct d as [|[|d]],p,f as [|[|f]];reflexivity.
Qed.

Lemma done r x p m f :
  final env r ->
  run m f (start p (wrap r x))=
    jump p m f 0 r x (trip env x r [] (Alarm.endpoint env r)).
Proof.
  intro fin. unfold jump. rewrite Nat.sub_0_r. destruct r as [|n t];[reflexivity|].
  unfold Alarm.endpoint. cbn [HeadResult.stop final] in *.
  destruct (read env n) as [[| |u]|] eqn:get;[reflexivity| |contradiction|reflexivity].
  cbn [trip]. destruct (hook n (wrap t x)) eqn:trip';[|reflexivity].
  destruct (@HeadStep.held env n get) as (i & ty & h & hit).
  destruct m as [|m];[reflexivity|].
  change (wrap (n::t) x) with (call n (wrap t x)).
  cbn [run_whnf_rounds]. rewrite (@Bare.initial mode env ps g n i ty h _ hit f p _),trip'.
  unfold alarm_response. cbn [gate]. now destruct (enter p f).
Qed.

Theorem resume w ds r : path env w ds r -> final env r ->
  forall p m f x,run m f (start p (wrap w x))=
    jump p m f (length ds) r x (trip env x w ds (Alarm.endpoint env r)).
Proof.
  induction 1 as [r|n t u ds r get path' ih];intros fin p m f x.
  - exact (@done r x p m f fin).
  - change (wrap (n::t) x) with (call n (wrap t x)).
    cbn [trip tl length]. rewrite get.
    destruct (@HeadStep.link env n u get) as (i & ty & h & j & b & a & hit).
    destruct m as [|m].
    + unfold jump,alarm_response. destruct (hook _ _);[reflexivity|].
      destruct (trip _ _ _ _ _);[reflexivity|]. now destruct (paid _ _ _).
    + cbn [run_whnf_rounds]. rewrite (@Bare.initial mode env ps g n i ty h _ hit f p _).
      destruct (hook n (wrap t x)).
      * unfold jump,alarm_response. cbn [gate]. now destruct (enter p f).
      * rewrite tick. destruct (enter p f);[|reflexivity].
        cbn [Syntax.bind]. rewrite HeadExact.beta_rounds,<-join. now apply ih.
Qed.
End Jump.

Print Assumptions tick.
Print Assumptions done.
Print Assumptions resume.
