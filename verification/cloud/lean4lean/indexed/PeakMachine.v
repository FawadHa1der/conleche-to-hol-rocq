(** Test the origin and use the all-marker point to decide which
    single batch to run. Both branches have the same query budget. *)
(** The complete numerical spectrum has only four shapes. Escape
    remains a separate condition even when all numerical ranks hold. *)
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

Local Abbreviation cost := PeakLower.cost.

Fixpoint ignore n (b:bool) : machine n :=
  match n with
  | 0=>stop b
  | S m=>query [] (fun _=>ignore m b)
  end.
Lemma ignored n b u : run (ignore n b) u=b.
Proof. induction n;[reflexivity|exact IHn]. Qed.

Theorem decide h k : 0<h ->
  exists a:machine (S (S (cost h k))), PeakLower.solves h k (top h k) a.
Proof.
  intro pos.
  destruct (proj2 (@PeakLower.exact_cut h k _ pos) (le_n _)) as [c high].
  assert (room : S (amount h k)<=cost h k)
    by (apply le_n_S,PeakCount.prev).
  destruct (proj2 (@GuardCover.exact_cut h k _ pos) room) as [b low].
  exists (query [] (fun y=>query (GuardLimit.point h) (fun x=>
    if y=?0 then if x<=?bcut h k then c else b else ignore _ false))).
  intros u wf. cbn [run].
  destruct (Nat.eqb_spec (val [] u) 0) as [zero|nz].
  - destruct (Nat.leb_spec (val (GuardLimit.point h) u) (bcut h k)) as [light|heavy].
    + rewrite (high u wf),(@top_iff h k u wf),(@GuardRank.reach h k u wf).
      unfold PeakLower.last. assert (early : leap u (out h k) (bcut h k) (GuardLimit.point h))
        by exact (conj light (GuardLimit.high h k)).
      split;[intro late;split;[split;[exact zero|now exists (GuardLimit.point h)]|assumption]|tauto].
    + rewrite (low u wf),(@PeakSpectrum.partial h k u wf heavy),(@GuardRank.reach h k u wf).
      tauto.
  - rewrite ignored,(@top_iff h k u wf),(@GuardRank.reach h k u wf). intuition discriminate.
Qed.

Definition numbers h k u := numerical (env (h+k) u (out h k)).
Definition total h k u := collapsed (env (h+k) u (out h k)).

Theorem bounds h k : 0<h ->
  (forall n (a:machine n), PeakLower.solves h k (numbers h k) a -> S (cost h k)<=n) /\
  exists a:machine (S (S (cost h k))), PeakLower.solves h k (numbers h k) a.
Proof.
  intro pos. split.
  - intros n a ok. apply (@PeakLower.required h k n a pos).
    intros u wf. rewrite <-(@PeakSpectrum.all h k u wf). apply ok,wf.
  - destruct (@decide h k pos) as [a ok]. exists a. intros u wf. unfold numbers.
    rewrite (@PeakSpectrum.all h k u wf). apply ok,wf.
Qed.

Fixpoint both m (a:machine m) n (b:machine n) : machine (m+n) :=
  match a in machine j return machine (j+n) with
  | stop flag=>if flag then b else ignore n false
  | query xs next=>query xs (fun y=>both (next y) b)
  end.

Lemma and_run m (a:machine m) n (b:machine n) u :
  run (both a b) u = run a u && run b u.
Proof.
  induction a as [[]|m xs next ih];cbn [both run];[reflexivity|apply ignored|apply ih].
Qed.

Theorem collapse h k : 0<h ->
  exists a:machine (S (S (cost h k))+(h+k+3)), PeakLower.solves h k (total h k) a.
Proof.
  intro pos. destruct (@decide h k pos) as [a ok]. destruct (SignalRouteFast.cost h k) as [b esc].
  exists (both a b). intros u wf. unfold total.
  rewrite and_run,andb_true_iff,(ok _ wf),(@PeakSpectrum.total h k u wf).
  assert (origin : top h k u -> val [] u=0).
  { rewrite (@top_iff h k u wf),(@GuardRank.reach h k u wf). tauto. }
  split;intros [yes rest];split;[assumption|now apply (esc _ wf (origin yes))|assumption|now apply (esc _ wf (origin yes))].
Qed.

Print Assumptions ignored.
Print Assumptions decide.
Print Assumptions bounds.
Print Assumptions and_run.
Print Assumptions collapse.
