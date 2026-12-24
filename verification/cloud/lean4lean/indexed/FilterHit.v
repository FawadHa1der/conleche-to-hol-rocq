(** A free route is a certificate of escape and can also pay the
    higher cut. Otherwise its base tells us which winners to skip. *)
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

From Joint Require PeakMachine PeakInterpolate PeakSpecial.

From Joint Require PeakStep PeakDecision.
From Joint Require PeakSplit PeakExact.
From Joint Require Import SignalRoute.

From Joint Require FilterCount.

From Joint Require FilterBudget.
Import SignalRouteFast.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation total := PeakMachine.total.


Lemma axis_le i xs : 0<nth i xs 0 -> forall r,nth r (axis i) 0<=nth r xs 0.
Proof. intros pos r. unfold axis. rewrite slot. destruct (Nat.eqb_spec r i);subst;lia. Qed.

Lemma axis_hit h k u n : axes h k u -> hit h k u n.
Proof.
  intros [i [lt off]]. exists (spike i (S n)). split.
  - rewrite (proj1 (@axis_test u i (S n) ltac:(lia)) off). lia.
  - exact (@pays_axis h k i (S n) lt).
Qed.

Lemma route_hit h k u n j : route h k j u -> val (line h k j 0) u<=n -> hit h k u n.
Proof.
  intros free lo. exists (line h k j (S n)). split.
  - now rewrite (proj1 (constant _ _ _ _) free).
  - exact (pays_line h k j (S n)).
Qed.

Lemma classify h k u : vlevel_wf (width h k) u ->
  (total h k u <-> val [] u=0 /\ hit h k u (bcut h k) /\ hit h k u (ccut h k) /\
    (axes h k u \/ routes h k u)).
Proof.
  intro wf. unfold total. rewrite (@PeakSpectrum.total h k u wf),
    (@top_iff h k u wf),(@GuardRank.reach h k u wf).
  destruct (Nat.eq_dec (val [] u) 0) as [zero|ne];[rewrite (@SignalRoute.exact h k _ wf zero)|].
  all:unfold hit;tauto.
Qed.

Lemma free_axis h k u : vlevel_wf (width h k) u -> axes h k u -> total h k u.
Proof.
  intros wf ax. apply classify;[assumption|]. split.
  - destruct ax as [i [_ off]]. now apply ZeroFace.zero in off as [off _].
  - split;[now apply axis_hit|]. split;[now apply axis_hit|auto].
Qed.

Lemma smaller h k j u : j<k -> ccut h k<val (axis (h+j)) u ->
  (hit h k u (ccut h k) <->
   exists xs,In xs (FilterBudget.batch h k j) /\ leap u (out h k) (ccut h k) xs).
Proof.
  intros lt high. split;[|intros (xs & _ & yes);now exists xs].
  rewrite PeakBatch.sufficient. intros [xs [[<-|m] yes]].
  - exists (PeakBatch.pulse h k). split;[now left|assumption].
  - apply in_map_iff in m as [[b [w i]] [<- listed]].
    exists (PeakBatch.ask h k (b,(w,i))). split;[right;apply in_map|exact yes].
    apply filter_In. split;[exact listed|]. unfold FilterBudget.keep. cbn [fst snd].
    destruct b;[|reflexivity]. destruct (FilterCount.present (h+j) w) eqn:e;[|reflexivity].
    apply FilterCount.here in e. apply PeakCount.member in listed as [len _].
    pose proof (proj1 (@FilterBudget.used h k w i j len e)) as pos.
    pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ pos)). exfalso.
    exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ high (Nat.le_trans _ _ _ H (proj1 yes)))).
Qed.

Theorem side_test h k j : 0<h -> j<k ->
  exists a:machine (amount h k),forall u,route h k j u ->
    (run a u=true <-> hit h k u (ccut h k)).
Proof.
  intros pos lt. pose proof (@FilterBudget.room h k j pos lt).
  destruct (amount h k) as [|n];[lia|].
  destruct (@PeakLower.room h k (FilterBudget.batch h k j) n ltac:(lia)) as [a ok].
  exists (query (axis (h+j)) (fun z=>if z<=?ccut h k then PeakMachine.ignore n true else a)).
  intros u free. cbn [run]. destruct (Nat.leb_spec (val (axis (h+j)) u) (ccut h k)).
  - rewrite PeakMachine.ignored. split;[intro;apply (@route_hit h k u _ j free)|auto].
    now rewrite side_base by assumption.
  - rewrite ok. symmetry. now apply smaller.
Qed.

Print Assumptions axis_hit.
Print Assumptions route_hit.
Print Assumptions classify.
Print Assumptions free_axis.
Print Assumptions smaller.
Print Assumptions side_test.
