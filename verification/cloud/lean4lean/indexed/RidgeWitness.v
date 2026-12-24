(** A common family for bounded rank and total collapse. On the
    all-marker line the raised floor still permits escape. Ordinary
    price repairs achieve the critical hit outside the full mask. *)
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

From Joint Require Import RidgeWorld.

Definition below_wall h k u := forall xs, val xs u<=val xs (wall h k).

Lemma under h k t : 0<h -> below_wall h k (fixup h k t).
Proof.
  intros pos xs. rewrite fixup_value,wall_value by assumption. apply Nat.max_le_compat_r.
  apply MarkerModel.below.
Qed.

Lemma under_drop h k : 0<h -> below_wall h k (GuardDrop.drop h k).
Proof.
  intros pos xs. rewrite wall_value by assumption.
  eapply Nat.le_trans;[apply GuardDrop.below|apply Nat.le_max_l].
Qed.

Lemma critical h k u P : 0<h -> goal h k P -> vlevel_wf (width h k) u -> below_wall h k u ->
  (P (env (h+k) u (out h k)) <-> exists xs,leap u (out h k) (bcut h k) xs).
Proof.
  intros pos want wf le.
  assert (zero : val [] u=0) by (specialize (le []);rewrite zero in le by assumption;lia).
  assert (allowed:GuardRay.allowed h k u).
  { split;[assumption|]. intro. apply Nat.le_trans with
      (val (GuardSignal.ray h k (S (GuardRay.cut h k))) (wall h k)).
    - apply le.
    - now apply lit. }
  pose proof (@GuardRay.equivalent h k u allowed).
  pose proof (@GuardRank.reach h k u wf).
  destruct want as [->| ->];cbv beta;unfold GuardRank.rank in *;tauto.
Qed.

Lemma repair h k t : In t (tickets h k) ->
  exists xs,leap (fixup h k t) (out h k) (bcut h k) xs.
Proof.
  intro member. destruct (@MarkerLower.repair h k t member) as [xs [lo hi]].
  assert (changed:sees h k t xs).
  { intro eq. apply (@MarkerWorld.misses h k xs). split;[now rewrite <-eq|exact hi]. }
  exists xs. split;[|assumption]. rewrite away_repair;[assumption|].
  exact (@GuardDrop.missing h k t xs member changed).
Qed.

Theorem classify h k P : 0<h -> goal h k P ->
  ~P (env (h+k) (wall h k) (out h k)) /\
  P (env (h+k) (GuardDrop.drop h k) (out h k)) /\
  forall t, In t (tickets h k) -> P (env (h+k) (fixup h k t) (out h k)).
Proof.
  intros pos want. split.
  - rewrite (@critical h k _ P pos want (wall_ok h k) (fun _=>le_n _)).
    intros [xs [lo hi]]. rewrite wall_value in lo by assumption.
    apply (@MarkerWorld.misses h k xs). split;lia.
  - split.
    + rewrite (@critical h k _ P pos want (GuardDrop.scoped h k) (@under_drop h k pos)).
      exists (GuardLimit.point h). apply GuardDrop.repair.
    + intros t mem. apply (@critical h k _ P pos want (fixup_ok h k t) (@under h k t pos)).
      now apply repair.
Qed.

Lemma live h k t xs : 0<h -> 0<val xs (wall h k) -> 0<val xs (fixup h k t).
Proof.
  intros pos high. pose proof (@GuardRaise.old h k t xs pos (@positive h k xs pos high)).
  rewrite fixup_value by assumption. lia.
Qed.

(** These witnesses also refute dropping the low test from the
    shallow regime at depth b. Even the wall pays zero at the
    origin, admits escape and has the high hit. *)
Theorem boundary h k : 0<h ->
  vlevel_wf (width h k) (wall h k) /\ depth (wall h k)=bcut h k /\
  val [] (wall h k)=0 /\
  (exists xs,gap (wall h k) (out h k) xs) /\
  (exists xs,leap (wall h k) (out h k) (ccut h k) xs) /\
  ~(exists xs,leap (wall h k) (out h k) (bcut h k) xs).
Proof.
  intro pos. split;[apply wall_ok|]. split;[apply wall_depth|]. split;[now apply zero|].
  set (t:=S (ccut h k+depth (out h k))).
  destruct (@GuardRay.escape h k (wall h k) t (@lit h k pos)) as [a b].
  unfold GuardRay.cut in a. split.
  - exists (GuardSignal.ray h k t). unfold gap,t in *;lia.
  - split.
    + exists (GuardSignal.ray h k t). split;[assumption|unfold t in *;lia].
    + intros [xs [lo hi]]. rewrite wall_value in lo by assumption.
      apply (@MarkerWorld.misses h k xs). split;lia.
Qed.

Print Assumptions under.
Print Assumptions under_drop.
Print Assumptions critical.
Print Assumptions repair.
Print Assumptions classify.
Print Assumptions live.
Print Assumptions boundary.
