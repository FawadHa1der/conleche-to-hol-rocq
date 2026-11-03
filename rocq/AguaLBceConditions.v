(** Bounds gained by each actual branch selector, including the polarity
    and short-circuit cases used at statement and loop boundaries. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBceConnect AguaLBceOperations AguaLBceLoads.
Import ListNotations X64Words AguaLBce AguaLBceFacts AguaLBceConnect AguaLBceOperations AguaLBceLoads.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceConditions.
Lemma word_nat_le n : U (W (Z.of_nat n))<=Z.of_nat n.
Proof.
  rewrite U_W; apply Z.mod_le; [lia|unfold wordModulus; compute; reflexivity].
Qed.
Theorem lenKey_sound l b k y : lenKey b=Some k -> AguaL.evalE b l=AguaL.Ok y -> U y<=keyLength l k.
Proof.
  destruct b; cbn [lenKey]; intros K E; try discriminate.
  - inversion K; subst k; cbn [AguaL.evalE] in E; inversion E; subst y; apply word_nat_le.
  - inversion K; subst k; cbn [AguaL.evalE] in E; inversion E; subst y; apply word_nat_le.
  - cbn [AguaL.evalE] in E; destruct (bind_ok E) as [u [T V]]; inversion V; subst y.
    rewrite (@keyT_length n b k l u K T); apply word_nat_le.
Qed.
Theorem holds_cmpF fa l op a b pol : Holds fa l -> AguaL.evalC (AguaL.Compare op a b) l=AguaL.Ok pol ->
  Holds (cmpF fa op a b pol) l.
Proof.
  intros H C; cbn [AguaL.evalC] in C; destruct (bind_ok C) as [va [EA Rest]].
  destruct (bind_ok Rest) as [vb [EB Value]]; assert (Pol : AguaL.evalCmp op va vb=pol) by congruence.
  destruct op; destruct pol; cbn [cmpF]; try exact H.
  - destruct (lenKey b) as [key|] eqn:K; [|exact H].
    apply holds_addLt; [exact H|intros _ _ v E; rewrite EA in E; inversion E; subst v].
    pose proof (@lenKey_sound l b key vb K EB); cbn [AguaL.evalCmp] in Pol; apply Z.ltb_lt in Pol; lia.
  - destruct (lenKey a) as [key|] eqn:K; [|exact H].
    apply holds_addLt; [exact H|intros _ _ v E; rewrite EB in E; inversion E; subst v].
    pose proof (@lenKey_sound l a key va K EA); cbn [AguaL.evalCmp] in Pol; apply Z.leb_gt in Pol; lia.
Qed.
Theorem holds_condF l c fa pol : Holds fa l -> AguaL.evalC c l=AguaL.Ok pol -> Holds (condF fa c pol) l.
Proof.
  revert fa pol; induction c; intros fa pol H C; cbn [condF]; [eapply holds_cmpF; eauto| | |].
  - destruct pol; [|exact H]; cbn [AguaL.evalC] in C.
    destruct (bind_ok C) as [b [B Q]]; destruct b; [apply IHc2; [apply IHc1; [exact H|exact B]|exact Q]|discriminate].
  - destruct pol; [exact H|]; cbn [AguaL.evalC] in C.
    destruct (bind_ok C) as [b [B Q]]; destruct b; [discriminate|apply IHc2; [apply IHc1; [exact H|exact B]|exact Q]].
  - cbn [AguaL.evalC] in C; destruct (bind_ok C) as [b [B Q]]; inversion Q; subst pol.
    rewrite Bool.negb_involutive; apply IHc; assumption.
Qed.
Theorem holds_condAll fa l c pol : Holds fa l -> AguaL.evalC c l=AguaL.Ok pol -> Holds (condAll fa c pol) l.
Proof.
  intros H C; apply holds_condF; [apply holds_addLoads; [exact H|eapply condLoads_sound,C]|exact C].
Qed.
Print Assumptions holds_condAll.
End AguaLBceConditions.
