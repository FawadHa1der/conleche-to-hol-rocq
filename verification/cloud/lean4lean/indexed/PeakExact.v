(** The adaptive procedure spends the exact lower bound. Once the
    extra high probes miss, the last low query replaces two tests. *)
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

From Joint Require PeakMachine PeakInterpolate PeakSpecial.

From Joint Require PeakStep PeakDecision.
Local Abbreviation hi := PeakBatch.ask.
Local Abbreviation lo := GuardCover.readout.
Local Abbreviation last := PeakSpecial.last.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation final := PeakSpecial.final.
Local Abbreviation old := MarkerCount.tickets.
Local Abbreviation all := PeakCount.tickets.

From Joint Require PeakSplit.
Local Abbreviation extra := PeakSplit.extra.

Definition first h k u := exists i, In i (old h k) /\ val (lo h k i) u<=bcut h k.
Definition second h k u := exists i, In i (old h k) /\ val (hi h k i) u<=ccut h k.
Definition rest h k u := exists xs, In xs (extra h k) /\ val xs u<=ccut h k.

Lemma propagation h k u i : In i (old h k) ->
  val (lo h k i) u<=bcut h k -> val (hi h k i) u<=ccut h k.
Proof.
  intros m le. pose proof (@PeakStep.near h k i u (@PeakStep.inside h k i m)). lia.
Qed.

Lemma early h k u : hit h k u (bcut h k) <->
  first h k u \/ val (point h) u<=bcut h k.
Proof.
  unfold hit. rewrite GuardCover.sufficient. split.
  - intros (x & [<-|m] & [ok _]);[now right|].
    apply in_map_iff in m as (i & <- & m). left. now exists i.
  - intros [(i & m & yes)|yes].
    + exists (lo h k i). split;[right;now apply in_map|].
      exact (conj yes (PeakStep.low (@PeakStep.inside h k i m))).
    + exists (point h). split;[now left|exact (conj yes (GuardLimit.high h k))].
Qed.

Lemma late h k u : 0<h -> (hit h k u (ccut h k) <->
  second h k u \/ rest h k u \/ val (hi h k (final h)) u<=ccut h k).
Proof.
  intro pos. rewrite PeakBatch.sufficient. split.
  - intros (x & [<-|m] & [ok _]).
    + right;left. exists (PeakBatch.pulse h k). split;[now left|assumption].
    + apply in_map_iff in m as (i & <- & m).
      apply (@PeakSplit.partition h k i pos) in m. rewrite in_app_iff in m.
      destruct m as [[<-|old_hit]|other];[now right;right|left;now exists i|].
      right;left. exists (hi h k i). split;[right;now apply in_map|assumption].
  - assert (use : forall i, In i (all h k) -> val (hi h k i) u<=ccut h k ->
      exists x, In x (PeakBatch.batch h k) /\ leap u (out h k) (ccut h k) x).
    { intros i m ok. exists (hi h k i). split;[right;now apply in_map|].
      exact (conj ok (PeakStep.high m)). }
    intros [(i & m & yes)|[(xs & [<-|m] & yes)|yes]].
    + apply (use i);[exact (@PeakStep.inside h k i m)|assumption].
    + exists (PeakBatch.pulse h k). split;[now left|exact (conj yes (PeakBatch.signal h k))].
    + apply in_map_iff in m as (i & <- & m). apply PeakSplit.separate in m as [ok _].
      now apply (use i).
    + apply (use (final h));[exact (proj1 (@PeakSpecial.listed h k pos))|assumption].
Qed.

Theorem both h k : 0<h -> exists a:machine (PeakLower.cost h k), forall u,
  run a u=true <-> hit h k u (bcut h k) /\ hit h k u (ccut h k).
Proof.
  intro pos. rewrite <-(@PeakSplit.size h k pos).
  destruct (@PeakDecision.decide tag (old h k) (hi h k) (lo h k) (bcut h k)
    (point h) (last h k) (extra h k) ltac:(cbn [PeakSplit.extra length];lia)) as [a ok].
  exists a. intro u. pose proof (@PeakStep.shortcut h k u pos) as endpt.
  rewrite (ok u (@propagation h k u) ltac:(tauto)),early,(@late h k u pos).
  assert (later : first h k u -> second h k u).
  { intros [i [m yes]]. exists i. split;[assumption|]. now apply propagation. }
  unfold first,second,rest in *. tauto.
Qed.

Theorem optimal h k n : 0<h ->
  ((exists a:machine n, PeakLower.solves h k (PeakMachine.numbers h k) a) <->
   S (PeakLower.cost h k)<=n).
Proof.
  intro pos. split.
  - intros [a ok]. exact (proj1 (@PeakMachine.bounds h k pos) n a ok).
  - intro le. induction le as [|m len [a ok]].
    + destruct (@both h k pos) as [a ok].
      exists (query [] (fun x=>if x=?0 then a else PeakMachine.ignore _ false)).
      intros u wf. unfold PeakMachine.numbers. rewrite (@PeakSpectrum.all h k u wf),
        (@top_iff h k u wf),(@GuardRank.reach h k u wf).
      cbn [run]. destruct (Nat.eqb_spec (val [] u) 0).
      * rewrite ok. unfold hit. tauto.
      * rewrite PeakMachine.ignored. intuition discriminate.
    + exists (query [] (fun _=>a)). exact ok.
Qed.

Theorem collapse h k : 0<h ->
  exists a:machine (S (PeakLower.cost h k)+(h+k+3)), PeakLower.solves h k (PeakMachine.total h k) a.
Proof.
  intro pos. destruct (proj2 (@optimal h k _ pos) (le_n _)) as [a ok]. destruct (SignalRouteFast.cost h k) as [b esc].
  exists (PeakMachine.both a b). intros u wf. unfold PeakMachine.total.
  rewrite PeakMachine.and_run,andb_true_iff,(ok _ wf). unfold PeakMachine.numbers.
  rewrite (@PeakSpectrum.all h k u wf),(@PeakSpectrum.total h k u wf).
  assert (origin : top h k u -> val [] u=0).
  { rewrite (@top_iff h k u wf),(@GuardRank.reach h k u wf). tauto. }
  split;intros [yes rest];split;[assumption|now apply (esc _ wf (origin yes))|assumption|now apply (esc _ wf (origin yes))].
Qed.

Print Assumptions collapse.
Print Assumptions propagation.
Print Assumptions early.
Print Assumptions late.
Print Assumptions both.
Print Assumptions optimal.
