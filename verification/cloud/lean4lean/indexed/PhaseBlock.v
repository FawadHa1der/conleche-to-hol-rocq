(** The positive ridge edits have no free axes or outside routes.
    Close their remaining route by charging the signal at a full
    marker. Only a signal strictly above the wall can detect this. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel HiddenModel HiddenCount WindowCount
  SupportWeight WindowGuard WinnerErase MarkerCount RidgeWorld RidgeWitness SignalRoute.
From Joint Require Import GuardSignal.
From Joint Require GuardDrop PeakCuts PeakMachine FilterHit RidgeGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Definition block h k t := VLMax (fixup h k t) (gate h (VLParam (h+k))).

Lemma scoped h k t : vlevel_wf (width h k) (block h k t).
Proof.
  split;[apply fixup_ok|].
  exact (proj2 (proj2 (@SupportWeight.formed (width h k) h (VLParam (h+k))
    ltac:(unfold width;lia) (Nat.lt_succ_diag_r _)))).
Qed.

Lemma price h k t : depth (block h k t)=S (width h k).
Proof.
  unfold block. cbn [depth]. rewrite fixup_depth,PeakCuts.gates. cbn [depth]. lia.
Qed.

Lemma peak_bound h k t x : val x (peak h)<=val x (fixup h k t).
Proof.
  destruct t as [[] [w i]];cbn [fixup make vlevel_eval].
  all:eapply Nat.le_trans;[|apply Nat.le_max_r];unfold reference,edit;
    cbn [vlevel_eval];unfold vlevel_imax_nat;destruct (val x (peak h));lia.
Qed.

Lemma outside_bound h k t x : 0<val x (outside h k) ->
  val x (peak (width h k))<=val x (fixup h k t).
Proof.
  intro pos. destruct t as [[] [w i]];cbn [fixup make vlevel_eval].
  all:unfold reference,edit;cbn [vlevel_eval];unfold vlevel_imax_nat;
    destruct (val x (outside h k));[lia|];destruct (val x (peak (width h k)));lia.
Qed.

Lemma no h k t : ~PeakMachine.total h k (block h k t).
Proof.
  intro yes. apply (@FilterHit.classify h k _ (scoped h k t)) in yes as [zero [_ [_ open_]]].
  apply (@test_gap h k _ zero) in open_ as [x gap].
  assert (bound:forall i,i<h+k -> nth i x 0<=val x (block h k t)).
  { intros i lt. unfold block. cbn [vlevel_eval]. eapply Nat.le_trans;[|apply Nat.le_max_l].
    destruct (lt_dec i h) as [small|big].
    - eapply Nat.le_trans;[apply peak_lower;exact small|apply peak_bound].
    - destruct (Nat.eq_dec (val x (outside h k)) 0) as [off|on].
      + rewrite (proj1 (@outside_zero h k x) off i ltac:(lia)). lia.
      + eapply Nat.le_trans;[|apply outside_bound;lia]. apply peak_lower. unfold width;lia. }
  destruct (@needs h k _ x gap bound) as [high [full|side]].
  - pose proof (proj1 (proj1 (SupportWeight.signal h x (VLParam (h+k))) full)).
    unfold block in high. cbn [vlevel_eval] in *. lia.
  - pose proof (@peak_lower (width h k) x (h+k) ltac:(unfold width;lia)).
    pose proof (@outside_bound h k t x side). unfold block in high. cbn [vlevel_eval] in high. lia.
Qed.

Theorem delayed h k t x : 0<h -> In t (tickets h k) ->
  val x (fixup h k t)<>val x (block h k t) ->
  code h x=repeat true h /\ val x (wall h k)<nth (h+k) x 0.
Proof.
  intros pos label diff.
  assert (on:code h x=repeat true h).
  { destruct (list_eq_dec Bool.bool_dec (code h x) (repeat true h));[assumption|].
    exfalso. apply diff. unfold block. cbn [vlevel_eval].
    rewrite (@closed h x _ (RidgeGate.raise_first (S (width h k))) n).
    fold (RidgeGate.ridge h k). rewrite fixup_value by assumption. lia. }
  split;[exact on|].
  assert (same:val x (fixup h k t)=val x (wall h k)).
  { destruct (Nat.eq_dec (val x (fixup h k t)) (val x (wall h k)));[assumption|].
    exfalso. exact (GuardDrop.missing label (@changes h k t x pos n) on). }
  pose proof (WindowGuard.cap h x (VLParam (h+k))). pose proof (peak_bound h k t x).
  unfold block in diff. cbn [vlevel_eval] in *. lia.
Qed.

Print Assumptions scoped.
Print Assumptions price.
Print Assumptions peak_bound.
Print Assumptions outside_bound.
Print Assumptions no.
Print Assumptions delayed.
