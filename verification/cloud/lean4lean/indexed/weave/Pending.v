(** Delta on a nonempty pending spine. Its length does not affect the
    rebuilding charge. Only a singleton can fire the bare native hook. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows ArrowMachine BottomView.
From Joint Require ComposeImage.
From Front Require Import HeadScan HeadStep.
From Bridge Require Bare.
From Live Require Twins.
From Beta Require Batch.
From Least Require Route.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition alarm n x (xs:list expr):=match xs with []=>Bare.hook n x | _=>false end.

Lemma clear n x xs : Bare.hook n x=false -> alarm n x xs=false.
Proof. now destruct xs. Qed.

Lemma native n x xs :
  core_reduce_native (core_apps (EConst n []) (x::xs))=
    if alarm n x xs then Decline UnsupportedExpression else Accept None.
Proof.
  destruct xs as [|y ys];[apply Bare.native_test|].
  generalize (EConst n []) as z. intros z.
  change (core_reduce_native (core_apps (EApp (EApp z x) y) ys)=Accept None).
  induction ys as [|a ys ih] in z,x,y|-*;[reflexivity|].
  exact (ih y a (EApp z x)).
Qed.

Section Row.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).

Lemma spent n x xs :
  step mode env ps g 0 (core_apps (EConst n []) (x::xs))=Decline OutOfFuel.
Proof.
  destruct (Batch.nonempty (EConst n []) x xs) as (a&b&eq). rewrite eq.
  unfold step,whnf_round_step,whnf_core_step.
  destruct (core_spine (EApp a b) []);reflexivity.
Qed.

Variables (n i:name) (ty:expr) (h:reducibility_hints) (y:expr).
Local Abbreviation found := (find_decl n env=Some (row i ty h (Some y))).

Lemma rebuilt f x xs : found ->
  whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g
    (core_apps (EConst n []) (x::xs))=Accept (core_apps (EConst n []) (x::xs)).
Proof.
  intro hit.
  assert (fn:whnf_core_method (checker_mode mode (S f) env ps) false g (EConst n [])=
    Accept (EConst n [])).
  { change ((_ <- get_constant env ps n [] ;; Accept (EConst n []))=Accept (EConst n [])).
    now rewrite (@HeadStep.get env ps n i ty h (Some y) hit). }
  destruct (Batch.nonempty (EConst n []) x xs) as (a&b&eq).
  rewrite eq. unfold whnf_core_step. rewrite <-eq,Batch.spine,app_nil_r.
  cbn [core_spine]. rewrite fn. cbn [Syntax.bind].
  unfold core_reduce_quotient,core_reduce_recursor.
  rewrite Batch.spine,app_nil_r. cbn [core_spine]. now rewrite hit.
Qed.

Lemma arithmetic rec f x xs : found ->
  core_reduce_nat rec f env g (core_apps (EConst n []) (x::xs))=Accept None.
Proof.
  intro hit. destruct xs as [|a xs].
  - exact (@HeadStep.native env g n i ty h (Some y) hit rec f x).
  - unfold core_reduce_nat. rewrite Batch.spine,app_nil_r.
    cbn [core_spine]. destruct xs;[now rewrite hit|reflexivity].
Qed.

Lemma finish f x xs e : found ->
  whnf_core_step (checker_mode mode f env ps) f env ps false g e=
    Accept (core_apps (EConst n []) (x::xs)) ->
  step mode env ps g f e=
    if alarm n x xs then Decline UnsupportedExpression
    else Accept (WhnfContinue (core_apps y (x::xs))).
Proof.
  intros hit ok. unfold step,whnf_round_step. rewrite ok. cbn [Syntax.bind].
  destruct (Batch.nonempty (EConst n []) x xs) as (a&b&eq).
  rewrite eq.
  change ((nat_hook <- core_reduce_native (EApp a b) ;;
    match nat_hook with
    | Some value => Accept (WhnfDone value)
    | None =>
        res <- core_reduce_nat (checker_mode mode f env ps) f env g (EApp a b) ;;
        match res with
        | Some value => Accept (WhnfDone value)
        | None => finish_whnf_unfold env ps (EApp a b)
        end
    end) = if alarm n x xs then Decline UnsupportedExpression
          else Accept (WhnfContinue (core_apps y (x::xs)))).
  rewrite <-eq,native. destruct (alarm n x xs);[reflexivity|].
  cbn [Syntax.bind]. rewrite arithmetic by exact hit. cbn [Syntax.bind].
  unfold finish_whnf_unfold,core_unfold. rewrite Batch.spine,app_nil_r.
  cbn [core_spine]. now rewrite (@HeadStep.get env ps n i ty h (Some y) hit).
Qed.

Lemma delta f x xs : found -> Bare.hook n x=false ->
  step mode env ps g (S f) (core_apps (EConst n []) (x::xs))=
    Accept (WhnfContinue (core_apps y (x::xs))).
Proof.
  intros hit ok. rewrite (@finish (S f) x xs _ hit (rebuilt f x xs hit)).
  now rewrite clear.
Qed.

Theorem rounds f x xs m target qs : found -> Bare.hook n x=false ->
  program g (core_apps y (x::xs)) -> core_supported target (core_apps y (x::xs))=true ->
  run_whnf_rounds (S (S m)) (step mode env ps g (S f)) (core_apps (EConst n []) (x::xs))=
    whnf (S (S f)) target qs g (core_apps y (x::xs)).
Proof.
  intros hit ok pg supp.
  rewrite <-(@Route.local env ps g _ (S (S f)) target qs pg supp).
  cbn [run_whnf_rounds]. rewrite delta by assumption.
  exact (@ComposeImage.local mode env ps g Twins.a _ m (S f) false pg).
Qed.
End Row.

Print Assumptions clear.
Print Assumptions native.
Print Assumptions spent.
Print Assumptions rebuilt.
Print Assumptions arithmetic.
Print Assumptions finish.
Print Assumptions delta.
Print Assumptions rounds.
