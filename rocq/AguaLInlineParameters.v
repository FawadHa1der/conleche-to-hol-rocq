(** Exact values in the shifted parameter range and untouched locals outside
    that range, without distinctness assumptions on caller arguments. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLInlineInitialization.
Import ListNotations X64Words AguaL AguaLInlineInitialization.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlineParameters.
Theorem put_params_outside o i vs t j : j<i \/ i+List.length vs<=j ->
  locals (putParams o i vs t) (j+o)=locals t (j+o).
Proof.
  revert i t; induction vs as [|v vs IH]; intros i t Outside; [reflexivity|].
  cbn [putParams]; rewrite IH; [|cbn [List.length] in Outside; lia].
  cbn [setLoc locals]; assert (E:Nat.eqb (j+o) (i+o)=false) by (apply Nat.eqb_neq; cbn [List.length] in Outside; lia).
  rewrite E; reflexivity.
Qed.
Theorem put_params_inside o i vs t j : j<List.length vs ->
  locals (putParams o i vs t) (i+j+o)=nth j vs (W 0%Z).
Proof.
  revert i t j; induction vs as [|v vs IH]; intros i t j Bound; [cbn in Bound; lia|].
  destruct j as [|j].
  - cbn [putParams nth]; rewrite Nat.add_0_r,put_params_outside; [cbn [setLoc locals]; rewrite Nat.eqb_refl; reflexivity|left; lia].
  - cbn [putParams nth]; replace (i+Datatypes.S j+o) with (i+1+j+o) by lia.
    apply IH; cbn [List.length] in Bound; lia.
Qed.
Lemma put_params_initial o vs t x : x<List.length vs -> locals (putParams o 0 vs t) (x+o)=localsInit vs x.
Proof. intro Bound; exact (@put_params_inside o 0 vs t x Bound). Qed.
Lemma put_params_after o vs t x : List.length vs<=x -> locals (putParams o 0 vs t) (x+o)=locals t (x+o).
Proof. intro Bound; apply put_params_outside; right; exact Bound. Qed.
Print Assumptions put_params_inside.
End AguaLInlineParameters.
