(** Total collapse for a public marker output, without a promise
    on the hidden scoped input. The additive gap depends only on
    the number of outside coordinates. *)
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

From Joint Require Import FilterHit.

From Joint Require Import FilterReuse.

From Joint Require FilterHeavy.

From Joint Require Import FilterLight.


Lemma light_axes h k u : vlevel_wf (width h k) u -> 0<val (axis (h+k)) u ->
  (axes h k u <-> total h k u).
Proof.
  intros wf on. split;[now apply free_axis|].
  rewrite classify by assumption. intros [zero [_ [_ [ax|free]]]];[assumption|].
  exfalso. exact (@signal_on h k u zero on free).
Qed.

Lemma light_route h k u : vlevel_wf (width h k) u -> light h k u ->
  val (axis (h+k)) u=0 -> (want h k k u <-> total h k u).
Proof.
  intros wf cheap off. rewrite classify by assumption. rewrite signal_off by assumption.
  assert (zero:val [] u=0) by (now apply ZeroFace.zero in off as [off _]).
  assert (early:hit h k u (bcut h k)) by (exists (point h);exact (conj cheap (GuardLimit.high h k))).
  assert (same:free_line h k (S k) u <-> route h k k u \/ free_line h k k u).
  { unfold free_line. split.
    - intros [j [lt free]]. destruct (Nat.eq_dec j k) as [->|ne];[auto|right;exists j;split;[lia|assumption]].
    - intros [free|[j [lt free]]];[exists k;auto|exists j;split;[lia|assumption]]. }
  unfold want. tauto.
Qed.

Theorem outside h k : 0<h -> 0<k ->
  exists b:machine (amount h k+k+2),forall u,vlevel_wf (width h k) u -> light h k u ->
    (run b u=true <-> total h k u).
Proof.
  intros pos out.
  destruct (@search h k k pos out (le_n _)) as [a ok].
  set (plain:=check_axes (h+k) stop false).
  destruct (@widen (S (k+amount h k)) _ plain ltac:(pose proof (@budget h k pos out);lia)) as [p eq].
  replace (amount h k+k+2) with (S (S (k+amount h k))) by lia.
  exists (query (axis (h+k)) (fun z=>if z=?0 then query (repeat 1 (width h k)) a else p)).
  intros u wf cheap. cbn [run]. destruct (Nat.eqb_spec (val (axis (h+k)) u) 0).
  - rewrite <-(@light_route h k u wf cheap e). exact (ok u cheap).
  - rewrite eq,<-(@light_axes h k u wf ltac:(lia)). unfold plain.
    rewrite (@scan (h+k) 0 stop u False ltac:(intro;cbn;tauto)).
    unfold any_axis,axes. intuition discriminate.
Qed.

Lemma no_sides h u : vlevel_wf (width h 0) u -> light h 0 u ->
  (total h 0 u <-> val [] u=0 /\ (any_axis h u \/ route h 0 0 u)).
Proof.
  intros wf cheap. rewrite classify by assumption.
  assert (ax:axes h 0 u <-> any_axis h u) by (unfold axes,any_axis;now rewrite Nat.add_0_r).
  assert (rt:routes h 0 u <-> route h 0 0 u).
  { split;[intros [j [le free]];replace j with 0 in free by lia;assumption|intro;exists 0;auto]. }
  assert (early:hit h 0 u (bcut h 0)) by (exists (point h);exact (conj cheap (GuardLimit.high h 0))).
  pose proof (@first_ok h 0 u cheap). unfold want in H. tauto.
Qed.

Theorem alone h : 0<h ->
  exists a:nat -> machine (amount h 0+0+2),forall u,vlevel_wf (width h 0) u -> light h 0 u ->
    (run (a (val (point h) u)) u=true <-> total h 0 u).
Proof.
  intro pos. destruct (Nat.eq_dec h 1) as [->|ne].
  - exists (fun m=>query [] (fun z=>query (line 1 0 0 (S m))
      (fun y=>stop ((z=?0) && ((m=?0) || (y<=?m)))))).
    intros u wf cheap. rewrite no_sides by assumption. cbn [run].
    rewrite andb_true_iff,orb_true_iff,!Nat.eqb_eq,Nat.leb_le.
    unfold route. cbv zeta. rewrite top_base.
    assert (one:val (point 1) u=0 <-> any_axis 1 u).
    { split;[intro;exists 0;split;[lia|assumption]|].
      intros [i [lt off]]. replace i with 0 in off by lia. exact off. }
    tauto.
  - assert (room:h+1<=amount h 0+1).
    { unfold amount. assert (2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
      assert (h<=h*2^(h-1)-h) by nia. lia. }
    destruct (@widen _ _ (FilterLight.last h 0) room) as [b eq].
    replace (amount h 0+0+2) with (S (amount h 0+1)) by lia.
    exists (fun _=>query [] (fun z=>if z=?0 then b else PeakMachine.ignore _ false)).
    intros u wf cheap. rewrite no_sides by assumption. cbn [run].
    destruct (Nat.eqb_spec (val [] u) 0).
    + rewrite eq,last_ok by assumption. tauto.
    + rewrite PeakMachine.ignored. intuition discriminate.
Qed.

Definition cost h k := amount h k+k+3.

Theorem upper h k : 0<h ->
  exists a:machine (cost h k),PeakLower.solves h k (total h k) a.
Proof.
  intro pos.
  assert (small:exists b:nat -> machine (amount h k+k+2),forall u,
    vlevel_wf (width h k) u -> light h k u ->
    (run (b (val (point h) u)) u=true <-> total h k u)).
  { destruct k as [|k];[now apply alone|].
    destruct (@outside h (S k) pos ltac:(lia)) as [b ok]. now exists (fun _=>b). }
  destruct small as [b cheap]. destruct (@FilterHeavy.heavy h k pos) as [c heavy].
  unfold cost. replace (amount h k+k+3) with (S (amount h k+k+2)) by lia.
  exists (query (point h) (fun m=>if m<=?bcut h k then b m else c m)).
  intros u wf. cbn [run]. destruct (Nat.leb_spec (val (point h) u) (bcut h k)).
  - now apply cheap.
  - now apply heavy.
Qed.

Theorem bounds h k : 0<h ->
  (forall n (a:machine n), PeakLower.solves h k (total h k) a -> amount h k+2<=n) /\
  exists a:machine (amount h k+k+3),PeakLower.solves h k (total h k) a.
Proof.
  intro pos. split;[|now apply upper].
  intros n a ok. pose proof (@GuardRaised.hidden h k n a collapsed pos (or_introl eq_refl) ok). lia.
Qed.

Print Assumptions light_axes.
Print Assumptions light_route.
Print Assumptions outside.
Print Assumptions no_sides.
Print Assumptions alone.
Print Assumptions upper.
Print Assumptions bounds.
