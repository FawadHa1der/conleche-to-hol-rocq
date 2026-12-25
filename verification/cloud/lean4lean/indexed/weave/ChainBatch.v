(** An opened frame uses one beta batch. It cannot absorb the next
    lambda, because the visible body ends in a variable or application.
    The next delta is performed in that very same round. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView.
From Joint Require PolicyCore.
From Front Require Import HeadStep.
From Bridge Require Bare.
From Beta Require Batch.
From Least Require Domain.
From Weave Require Pending Frame Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma neutral xs :
  match body (Frame.frame xs) with ELam _ _ _ _=>false | _=>true end =true.
Proof.
  unfold Frame.frame. rewrite Frame.emit. destruct xs as [|x xs];[reflexivity|].
  cbn [map]. destruct (Batch.nonempty (body (var 0)) (body x) (map body xs))
     as (a&b&->). reflexivity.
Qed.

Lemma batch b xs x ys : Frame.closed xs ->
  core_beta (Domain.value b (Frame.frame xs)) (x::map body ys)=
    core_apps x (map body (xs++ys)).
Proof.
  intro sc. change (core_beta_collect (body (Frame.frame xs)) (map body ys) [x]=
    core_apps x (map body (xs++ys))).
  assert (eq:instantiate_many (body (Frame.frame xs)) [x]=core_apps x (map body xs)).
  { rewrite <-(@Frame.beta b xs x sc). symmetry. apply Batch.finish. }
  rewrite map_app. destruct ys as [|y ys].
  - rewrite app_nil_r. now rewrite Batch.finish.
  - cbn [map]. rewrite Batch.neutral by apply neutral. rewrite eq.
    unfold core_apps. now rewrite fold_left_app.
Qed.

Section Step.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).

Lemma consume b xs x ys f : Frame.closed xs ->
  whnf_core_step (checker_mode mode f env ps) f env ps false g
    (core_apps (Domain.value b (Frame.frame xs)) (x::map body ys))=
  PolicyCore.local mode f env ps g (core_apps x (map body (xs++ys))).
Proof.
  intro sc. rewrite <-(@batch b xs x ys sc). apply PolicyCore.apply_batch.
Qed.

Lemma pass b xs n a c t x ys f :
  Frame.closed xs -> Chain.hit env n a c t -> Bare.hook n x=false ->
  step mode env ps g f
    (core_apps (Domain.value b (Frame.frame xs)) (call n x::map body ys))=
    if 2<=?f then Accept (WhnfContinue (core_apps (Domain.value a t)
      (x::map body (xs++ys)))) else Decline OutOfFuel.
Proof.
  intros sc hit ok. destruct f as [|[|f]].
  - unfold step,whnf_round_step. rewrite consume by assumption. reflexivity.
  - unfold step,whnf_round_step. rewrite consume by assumption.
    destruct (Batch.nonempty (EConst n []) x (map body (xs++ys))) as (u&v&eq).
    change (core_apps (call n x) (map body (xs++ys))=EApp u v) in eq. rewrite eq.
    rewrite PolicyCore.expand_core.
    unfold whnf_core_step. destruct (core_spine (EApp u v) []);reflexivity.
  - assert (built:whnf_core_step (checker_mode mode (S (S f)) env ps)
      (S (S f)) env ps false g
      (core_apps (Domain.value b (Frame.frame xs)) (call n x::map body ys))=
      Accept (core_apps (EConst n []) (x::map body (xs++ys)))).
    { rewrite consume by assumption. exact (@Pending.rebuilt mode env ps g n n
        (paint (arr a c)) HintOpaque (Domain.value a t) f _ _ hit). }
    rewrite (@Pending.finish mode env ps g n n (paint (arr a c)) HintOpaque
        (Domain.value a t) _ _ _ _ hit built). now rewrite Pending.clear.
Qed.
End Step.

Print Assumptions neutral.
Print Assumptions batch.
Print Assumptions consume.
Print Assumptions pass.
