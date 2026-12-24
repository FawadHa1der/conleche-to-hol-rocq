(** Three competitors to F in addition to the U masked coordinates.
    Their disagreement regions are pairwise disjoint. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import HiddenCount HiddenWitness HiddenShift.

Definition origin U := VLMax (VLIMax bump (VLParam 0)) (full U).
Definition pair U := VLMax (F U) (VLIMax (VLSucc (VLParam 1)) (VLParam 0)).
Definition unit U := VLMax (F U) (VLIMax (VLSucc (VLSucc VLZero)) (VLParam 1)).

Section Lower.
Variable U:nat.
Hypothesis two : 2 <= U.

Lemma bounded xs b : (forall i, nth i xs 0 <= b) -> val xs (full U) <= b.
Proof. intro c. apply collect_bound. intros i _. apply c. Qed.

Lemma at_zero : val [] (full U) = 0.
Proof. pose proof (@bounded [] 0 ltac:(intros [|i];cbn;lia)). lia. Qed.

Lemma covers xs : nth 1 xs 0 <= val xs (full U).
Proof. apply collect_lower,in_seq. lia. Qed.

Lemma origin_spec : vlevel_wf U (origin U) /\ depth (origin U) = 1 /\
  recognize U (origin U) = false.
Proof.
  destruct (@full_spec U two) as (wf & dep & _).
  assert (w : vlevel_wf U (origin U)) by (unfold origin,bump;cbn [vlevel_wf];intuition lia).
  split;[exact w|]. split;[unfold origin,bump;cbn [depth];now rewrite dep|].
  destruct (recognize U (origin U)) eqn:r;[|reflexivity].
  assert (z : val [] (origin U) = 0) by (unfold origin;cbn [vlevel_eval];rewrite at_zero;reflexivity).
  assert (big : 2 <= val [1] (origin U)) by (unfold origin;apply Nat.le_max_l).
  destruct (proj1 (@detect U _ w) r [1] ltac:(lia)) as (i & t & hi & le & eq & _).
  assert (nth i [1] 0 <= 1) by (destruct i as [|[|i]];cbn;lia). lia.
Qed.
Lemma ceiling xs : (forall i, nth i xs 0 <= 2) -> nth 0 xs 0 <= 1 ->
  val xs (F U) <= 2.
Proof.
  intros c h. pose proof (bounded c). unfold F,bump. cbn [vlevel_eval]. lia.
Qed.

Lemma impossible v z k : vlevel_wf U v -> val [] v = 1 ->
  val [0;2] v <= 2 -> z <= 1 -> 0 < k -> z < k ->
  S k <= val [z;k] v -> recognize U v = false.
Proof.
  intros wf a b c d f g. destruct (recognize U v) eqn:r;[|reflexivity].
  destruct (proj1 (@detect U _ wf) r [z;k] ltac:(lia)) as (i & t & hi & le & eq & low).
  destruct i as [|[|i]];[cbn in eq;lia| |destruct i;cbn in eq;lia].
  specialize (low [0;2]). cbn in eq,low. lia.
Qed.

Lemma pair_spec : vlevel_wf U (pair U) /\ depth (pair U) = 1 /\
  recognize U (pair U) = false.
Proof.
  destruct (@F_spec U two) as (wf & dep & _).
  assert (w : vlevel_wf U (pair U)) by (unfold pair;cbn [vlevel_wf];intuition lia).
  split;[exact w|]. split;[unfold pair;cbn [depth];now rewrite dep|].
  apply (@impossible _ 1 2 w);try lia.
  - unfold pair,F,bump. cbn [vlevel_eval]. rewrite at_zero. reflexivity.
  - apply Nat.max_lub;[apply ceiling;[intros [|[|[|i]]];cbn;lia|cbn;lia]|]. cbn;lia.
  - apply Nat.le_max_r.
Qed.

Lemma unit_spec : vlevel_wf U (unit U) /\ depth (unit U) = 2 /\
  recognize U (unit U) = false.
Proof.
  destruct (@F_spec U two) as (wf & dep & _).
  assert (w : vlevel_wf U (unit U)) by (unfold unit;cbn [vlevel_wf];intuition lia).
  split;[exact w|]. split;[unfold unit;cbn [depth];now rewrite dep|].
  apply (@impossible _ 0 1 w);try lia.
  - unfold unit,F,bump. cbn [vlevel_eval]. rewrite at_zero. reflexivity.
  - apply Nat.max_lub;[apply ceiling;[intros [|[|[|i]]];cbn;lia|cbn;lia]|]. cbn;lia.
  - apply Nat.le_max_r.
Qed.
End Lower.

Definition competitor U i :=
  match i with
  | 0 => origin U
  | 1 => pair U
  | S (S j) => if j <? U then Mi U j else unit U
  end.

Definition region U i xs :=
  match i with
  | 0 => val xs (full U) = 0
  | 1 => 0 < val xs (full U) /\ 0 < nth 0 xs 0 /\ 0 < nth 1 xs 0
  | S (S j) =>
    0 < val xs (full U) /\ (nth 0 xs 0 = 0 \/ nth 1 xs 0 = 0) /\
    if j <? U then 1 < val xs (F U) /\ single U j xs else val xs (F U) = 1
  end.

Lemma locate U i xs : 2 <= U -> val xs (competitor U i) <> val xs (F U) ->
  region U i xs.
Proof.
  intros two diff.
  pose proof (@covers U two xs) as cy.
  assert (cx : nth 0 xs 0 <= val xs (full U)) by (apply collect_lower,in_seq;lia).
  destruct i as [|[|i]];cbn [region competitor] in *.
  - unfold origin,F,bump in diff. cbn [vlevel_eval] in diff.
    unfold vlevel_imax_nat in diff. destruct (nth 0 xs 0);lia.
  - unfold pair,F,bump in diff. cbn [vlevel_eval] in diff.
    unfold vlevel_imax_nat in diff. destruct (nth 0 xs 0);lia.
  - destruct (Nat.ltb_spec i U).
    + destruct (@different U i xs two H diff) as [s big]. split.
      * pose proof (@collect_lower (seq 0 U) xs i ltac:(apply in_seq;lia)).
        unfold full. destruct s;lia.
      * split;[|auto]. destruct s as [pos neg]. destruct i.
        -- right. apply neg;lia.
        -- left. apply neg;lia.
    + unfold unit,F,bump in diff |- *. cbn [vlevel_eval] in diff |- *.
      unfold vlevel_imax_nat in diff. destruct (nth 1 xs 0);lia.
Qed.

Lemma disjoint U i j xs : i < U+3 -> j < U+3 ->
  region U i xs -> region U j xs -> i = j.
Proof.
  destruct i as [|[|i]],j as [|[|j]];cbn [region];intros a b x y;try lia.
  destruct (Nat.ltb_spec i U),(Nat.ltb_spec j U);try lia.
  destruct x as (_ & _ & _ & s),y as (_ & _ & _ & t).
  rewrite (HiddenModel.unique H s t). reflexivity.
Qed.

Print Assumptions bounded.
Print Assumptions at_zero.
Print Assumptions covers.
Print Assumptions origin_spec.
Print Assumptions ceiling.
Print Assumptions impossible.
Print Assumptions pair_spec.
Print Assumptions unit_spec.
Print Assumptions locate.
Print Assumptions disjoint.
