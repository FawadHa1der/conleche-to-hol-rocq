(** A pair of depth-two levels for each label. Distinguishing the
    two levels forces the designated pattern and either a baseline
    valuation or a strict maximum at the designated coordinate. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LevelAxis RayLabels.

Definition high (k:option nat) :=
  match k with None => VLSucc (VLSucc VLZero) | Some i => VLParam i end.
Definition skip k j := match k with None => false | Some i => i =? j end.

Section Label.
Variable (ys:list nat) (k:option nat).
Local Abbreviation val := vlevel_eval.

Fixpoint floor n :=
  match n with
  | 0 => VLSucc VLZero
  | S j => if skip k j then floor j else
      VLMax (floor j) (if atn ys j =? 0 then VLIMax (high k) (VLParam j) else VLParam j)
  end.
Fixpoint gated n :=
  match n with
  | 0 => high k
  | S j => if skip k j || (atn ys j =? 0) then gated j else VLIMax (gated j) (VLParam j)
  end.
Definition other n := VLMax (floor n) (gated n).

Lemma legal n U : n <= U -> vlevel_wf U (high k) ->
  vlevel_wf U (floor n) /\ vlevel_wf U (gated n) /\ depth (floor n) <= 2 /\ depth (gated n) <= 2.
Proof.
  intros cap ok. assert (small : depth (high k) <= 2) by (destruct k;cbn;lia).
  induction n as [|n ih].
  - cbn [floor gated depth vlevel_wf]. repeat split;try assumption;lia.
  - destruct (ih ltac:(lia)) as (a & b & c & d).
    cbn [floor gated]. destruct (skip k n),(atn ys n =? 0);
      cbn [orb depth vlevel_wf];repeat split;try assumption;lia.
Qed.

Lemma criterion n xs :
  (val xs (floor n) < val xs (gated n) <->
    1 < val xs (high k) /\ forall j, j < n -> skip k j = false ->
      atn xs j < val xs (high k) /\ (atn xs j = 0 <-> atn ys j = 0)) /\
  (val xs (floor n) < val xs (gated n) -> val xs (gated n) = val xs (high k)).
Proof.
  induction n as [|n [ih keep]].
  - cbn [floor gated vlevel_eval]. split;[split;[intros;split;[assumption|intros;lia]|tauto]|auto].
  - cbn [floor gated]. destruct (skip k n) eqn:kind.
    + cbn [orb]. split;[rewrite ih|exact keep]. split;intros [h rest];split;[exact h| |exact h|].
      * intros j lt off. destruct (Nat.eq_dec j n);[subst;congruence|apply rest;auto;lia].
      * intros j lt off. apply rest;auto;lia.
    + assert (extend : forall (P:nat -> Prop),
        (forall j, j < S n -> skip k j = false -> P j) <->
        (forall j, j < n -> skip k j = false -> P j) /\ P n).
      { intro P. split.
        - intro all. split;[intros j low;apply all;lia|apply all;auto].
        - intros [all last] j lt off. destruct (Nat.eq_dec j n);[now subst|apply all;auto;lia]. }
      rewrite extend. cbn [orb]. destruct (Nat.eqb_spec (atn ys n) 0);
        cbn [vlevel_eval];fold (atn xs n); unfold vlevel_imax_nat;
        destruct (atn xs n);try lia.
      all: split; [split;[intro ok;destruct (proj1 ih ltac:(lia)) as [lo rest];
        split;[exact lo|split;[exact rest|lia]]|intros [lo [rest more]];
        pose proof (proj2 ih (conj lo rest));lia]|lia].
Qed.

Lemma iff_hit n xs :
  val xs (floor n) <> val xs (other n) <->
    1 < val xs (high k) /\ forall j, j < n -> skip k j = false ->
      atn xs j < val xs (high k) /\ (atn xs j = 0 <-> atn ys j = 0).
Proof.
  rewrite <- (proj1 (criterion n xs)). unfold other. cbn [vlevel_eval]. lia.
Qed.
End Label.

Print Assumptions legal.
Print Assumptions criterion.
Print Assumptions iff_hit.
