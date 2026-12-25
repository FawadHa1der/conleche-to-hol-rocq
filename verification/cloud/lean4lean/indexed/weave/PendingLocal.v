(** A named application has the same depth cost as the inline application.
    It needs two rounds, including the final local result. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows ArrowMachine BottomView.
From Joint Require BottomRawInfer.
From Front Require Import HeadStep.
From Bridge Require Bare.
From Least Require Domain DomainRun.
From Weave Require Pending Frame Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem rounds mode env ps g n a b t p xs m f target qs :
  Chain.hit env n a b t ->
  program g (body (Frame.feed (DomainRun.applied a t p) xs)) ->
  run_whnf_rounds m (step mode env ps g f)
    (core_apps (EConst n []) (body p::map body xs))=
  if 2<=?m then whnf (S f) target qs g (body (Frame.feed (DomainRun.applied a t p) xs))
  else Decline OutOfFuel.
Proof.
  intros hit pg.
  assert (clear:Bare.hook n (body p)=false) by now destruct p.
  assert (supp:core_supported target (body (Frame.feed (DomainRun.applied a t p) xs))=true)
    by apply BottomRawInfer.support.
  rewrite <-Frame.applied in pg,supp|-*.
  destruct m as [|[|m]];[reflexivity| |].
  - cbn [run_whnf_rounds]. destruct f as [|f];[now rewrite Pending.spent|].
    now rewrite (@Pending.delta mode env ps g n n (paint (arr a b))
       HintOpaque (Domain.value a t) f _ _ hit clear).
  - cbn [Nat.leb]. destruct f as [|f].
    + cbn [run_whnf_rounds]. rewrite Pending.spent.
      rewrite (@public_core _ _ _ 1 _ pg supp). unfold Domain.value.
      rewrite apply_batch. reflexivity.
    + exact (@Pending.rounds mode env ps g n n (paint (arr a b)) HintOpaque
      (Domain.value a t) f _ _ m target qs hit clear pg supp).
Qed.

Print Assumptions rounds.
