(** Replace only the full-mask floor. The resulting prices are
    obtained from the original prices by a common maximum, even
    when the change takes them above the original reference. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

From Joint Require MarkerLower.
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise
  GuardSignal GuardRank GuardRay GuardOrigin GuardRaised GuardBlock GuardFocus GuardMachine.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).
From Joint Require Import PeakCuts.

From Joint Require PeakCount PeakSpectrum.

From Joint Require PeakBatch.

From Joint Require Import PeakEdit.

From Joint Require PeakPack PeakRepair.

From Joint Require PeakLower SignalRouteFast.

From Joint Require PeakMachine.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require DepthFloor DepthTotal.

From Joint Require Import RidgeGate.

Definition make h k x y :=
  VLMax (VLMax (VLIMax x (outside h k)) (ridge h k)) y.

Definition wall h k := make h k (reference (width h k)) (reference h).

Definition fixup h k (t:tag) :=
  let '(b,(w,i)):=t in
  if b then make h k (edit (width h k) w i) (reference h)
  else make h k (reference (width h k)) (edit h w i).

Lemma wall_ok h k : vlevel_wf (width h k) (wall h k).
Proof.
  destruct (MarkerWorld.formed_all h k [] 0) as [[[a _] y] _].
  exact (conj (conj a (RidgeGate.scoped h k)) y).
Qed.

Lemma fixup_ok h k t : vlevel_wf (width h k) (fixup h k t).
Proof.
  destruct t as [[] [w i]];destruct (MarkerWorld.formed_all h k w i)
    as [_ [[[a _] y] [[[v _] z] _]]].
  - exact (conj (conj a (RidgeGate.scoped h k)) y).
  - exact (conj (conj v (RidgeGate.scoped h k)) z).
Qed.

Lemma wall_depth h k : depth (wall h k)=bcut h k.
Proof.
  unfold wall,make,ridge. cbn [depth]. rewrite gates,first_depth,!price,outer0.
  unfold width;lia.
Qed.

Lemma fixup_depth h k t : depth (fixup h k t)=bcut h k.
Proof.
  destruct t as [[] [w i]];unfold fixup,make,ridge;cbn [depth];
    rewrite gates,first_depth,price,outer0,DepthFloor.edited;unfold width;lia.
Qed.

Lemma wall_value h k xs : 0<h ->
  val xs (wall h k)=Nat.max (val xs (base h k)) (val xs (ridge h k)).
Proof.
  intro pos. pose proof (@RidgeGate.covers h k xs pos).
  unfold wall,make,base,WindowWorld.base,wrap. cbn [vlevel_eval]. lia.
Qed.

Lemma fixup_value h k t xs : 0<h ->
  val xs (fixup h k t)=Nat.max (val xs (variant h k t)) (val xs (ridge h k)).
Proof.
  intro pos. pose proof (@RidgeGate.covers h k xs pos).
  destruct t as [[] [w i]];unfold fixup,make,variant,outer,inner,WindowWorld.change,
    WindowWorld.base,wrap;cbn [vlevel_eval];lia.
Qed.

Lemma absent h k xs : code h xs<>repeat true h -> val xs (wall h k)=val xs (base h k).
Proof.
  intro away. unfold wall,make,base,WindowWorld.base,wrap. cbn [vlevel_eval].
  now rewrite missing.
Qed.

Lemma away_repair h k t xs : code h xs<>repeat true h ->
  val xs (fixup h k t)=val xs (variant h k t).
Proof.
  intro away. destruct t as [[] [w i]];unfold fixup,make,variant,outer,inner,WindowWorld.change,
    WindowWorld.base,wrap;cbn [vlevel_eval];now rewrite missing.
Qed.

Lemma zero h k : 0<h -> val [] (wall h k)=0.
Proof.
  intro pos. rewrite absent;[now apply MarkerWorld.low|].
  intro on. pose proof (proj1 (GuardLimit.full h []) on 0 pos). now inversion H.
Qed.

Lemma lit h k : 0<h -> GuardRay.light h k (wall h k).
Proof.
  intro pos. unfold GuardRay.light,GuardRay.cut. eapply Nat.le_trans;[|exact (GuardSignal.ray_cap h k (S (ccut h k)))].
  unfold wall,make,base,WindowWorld.base,wrap. cbn [vlevel_eval]. rewrite RidgeGate.ray by assumption. lia.
Qed.

Lemma positive h k xs : 0<h -> 0<val xs (wall h k) -> 0<val xs (base h k).
Proof.
  intro pos. destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [full|ne].
  - intro. pose proof (proj2 (proj1 (SupportWeight.signal h xs VLZero) full) pos).
    pose proof (GuardDrop.covers h xs). unfold base. cbn [vlevel_eval]. lia.
  - now rewrite absent by assumption.
Qed.

Lemma changes h k t xs : 0<h -> val xs (fixup h k t)<>val xs (wall h k) -> sees h k t xs.
Proof.
  intros pos diff e. apply diff. rewrite fixup_value,wall_value,e by assumption. reflexivity.
Qed.

Lemma full_drop h k xs : val xs (GuardDrop.drop h k)<>val xs (wall h k) ->
  code h xs=repeat true h.
Proof.
  intro diff. destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h));[assumption|].
  rewrite absent in diff by assumption. now apply (@GuardDrop.full h k xs).
Qed.

Print Assumptions wall_ok.
Print Assumptions fixup_ok.
Print Assumptions wall_depth.
Print Assumptions fixup_depth.
Print Assumptions wall_value.
Print Assumptions fixup_value.
Print Assumptions absent.
Print Assumptions away_repair.
Print Assumptions zero.
Print Assumptions lit.
Print Assumptions positive.
Print Assumptions changes.
Print Assumptions full_drop.
