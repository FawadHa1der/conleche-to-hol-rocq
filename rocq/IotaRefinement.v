(** Source iota's actual recursive certificates preserve success refinement
    of their checker callbacks, including false and declined results. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall IotaExecution ResultRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module IotaRefinement.
Import BlockInstallation ResultRefinement IotaExecution.
Section Refine.
Variables p q:CheckerOps.
Hypothesis ops:OpsRefines p q.
Theorem certificates:forall args env d ty,
  Refines(iotaCertsFull p env d ty args)(iotaCertsFull q env d ty args).
Proof.
  induction args as[|a args ih];intros env d ty;[apply reflexive|].
  destruct ty;cbn[iotaCertsFull];steps.
Qed.
Theorem list_equality:forall xs ys env d,Refines(defEqList p env d xs ys)(defEqList q env d xs ys).
Proof. induction xs;intros[]env d;cbn[defEqList];steps. Qed.
#[local] Hint Resolve certificates list_equality:refinement.
Theorem index:forall env d mI rP cnP ty args idx,
  Refines(iotaIndexOk p env d mI rP cnP ty args idx)(iotaIndexOk q env d mI rP cnP ty args idx).
Proof. intros;unfold iotaIndexOk;steps. Qed.
#[local] Hint Resolve index:refinement.
Theorem fire:forall mode env d cv mI rP rl cvj us usj args margs,
  Refines(fireCheck mode p env d cv mI rP rl cvj us usj args margs)
    (fireCheck mode q env d cv mI rP rl cvj us usj args margs).
Proof. intros;unfold fireCheck;steps. Qed.
#[local] Hint Resolve fire:refinement.
Theorem prepared:forall mode env d cv mI rP rules us args major,
  Refines(iotaPrepared mode p env d cv mI rP rules us args major)
    (iotaPrepared mode q env d cv mI rP rules us args major).
Proof. intros;unfold iotaPrepared;steps. Qed.
#[local] Hint Resolve prepared:refinement.
Theorem recursor:forall mode prep prep',
  (forall env d c rules major,Refines(prep env d c rules major)(prep' env d c rules major)) ->
  forall env d e,Refines(iotaRec mode p prep env d e)(iotaRec mode q prep' env d e).
Proof. intros;unfold iotaRec;steps. Qed.
End Refine.
End IotaRefinement.
Print Assumptions IotaRefinement.recursor.
