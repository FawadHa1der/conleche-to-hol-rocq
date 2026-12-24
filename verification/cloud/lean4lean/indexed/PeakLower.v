(** The exact cost of the last independent cut and a second charge
    for the zero test when deciding all numerical ranks. *)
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

Definition solves h k (P:VLevel->Prop) n (a:machine n) :=
  forall u, vlevel_wf (width h k) u -> (run a u=true <-> P u).

Definition last h k u := hit h k u (ccut h k).
Definition cost h k := S (PeakCount.price h k).

Lemma budget h k qs : 0<h ->
  (forall u, vlevel_wf (width h k) u ->
    (forall xs, val xs u<=val xs (ref h k)) ->
    (forall xs, 0<val xs (ref h k) -> 0<val xs u) ->
    last h k u -> exists xs, In xs qs /\ val xs u<>val xs (ref h k)) ->
  cost h k <= length qs.
Proof.
  intros pos sep. apply PeakPack.count.
  - apply sep;[apply GuardDrop.scoped| | |apply dropped].
    + intro xs. unfold ref. cbn [vlevel_eval]. lia.
    + intros. apply positive;assumption.
  - intros t mem. apply sep;[exact (proj2 (formed h k t))|apply below| |].
    + intros. apply unchanged;assumption.
    + exists (PeakBatch.ask h k t). now apply PeakRepair.repair.
Qed.

Theorem cut h k qs : exists a : machine (length qs), forall u,
  run a u = true <-> exists xs, In xs qs /\ leap u (MarkerWorld.out h k) (ccut h k) xs.
Proof.
  exists (GuardMachine.scan (MarkerWorld.out h k) (ccut h k) qs false).
  intro u. rewrite GuardMachine.scanned. split;[intros [bad|yes];[discriminate|exact yes]|now right].
Qed.

(** Ignore the answers to padding questions. In particular, padding the
    empty batch must not turn a leap at [] into a positive decision. *)
Theorem room h k qs n : length qs <= n -> exists a : machine n, forall u,
  run a u = true <-> exists xs, In xs qs /\ leap u (MarkerWorld.out h k) (ccut h k) xs.
Proof.
  intro bound. induction bound as [|n le [a ok]].
  - exact (cut h k qs).
  - exists (query [] (fun _ => a)). exact ok.
Qed.

Theorem exact_cut h k n : 0<h ->
  ((exists a:machine n, solves h k (last h k) a) <-> cost h k<=n).
Proof.
  intro pos. split.
  - intros [a ok]. rewrite <-(HiddenCount.size a (ref h k)).
    apply budget;[assumption|]. intros u wf _ _ yes. apply HiddenCount.separate.
    intro eq. apply (@misses h k). change (last h k (ref h k)).
    apply (ok _ (proj1 (formed h k (false,([],0))))). rewrite <-eq. now apply (ok u wf).
  - intro enough. unfold cost in enough. rewrite <-PeakBatch.size in enough.
    destruct (@room h k _ n enough) as [a ok]. exists a. intros u _.
    rewrite ok. symmetry. apply PeakBatch.sufficient.
Qed.

Theorem required h k n (a:machine n) : 0<h -> solves h k (top h k) a -> S (cost h k)<=n.
Proof.
  intros pos ok.
  assert (no : run a (ref h k)<>true).
  { intro yes. pose proof (proj1 (formed h k (false,([],0)))) as wf.
    apply (@misses h k). apply (@top_iff h k _ wf). now apply (ok _ wf). }
  assert (room : cost h k <= Nat.pred n).
  { rewrite <-(GuardBudget.size a (ref h k)). apply budget;[assumption|].
    intros u wf le agree test.
    assert (result : run a u=true) by (apply (ok u wf);now apply lower).
    apply (@GuardBudget.saving n a _ _ (GuardRaise.shift u));[assumption| |congruence|].
    - intros xs live. symmetry. apply GuardRaise.unchanged,agree,live.
    - intro eq. rewrite eq in result. pose proof (GuardRaise.scoped wf) as ws.
      apply (ok _ ws) in result. apply (@top_iff h k _ ws) in result.
      exact (@GuardRaise.fails h k u (GuardRank.rank h k) (or_intror eq_refl) wf (proj1 result)). }
  unfold cost in *. lia.
Qed.

Print Assumptions budget.
Print Assumptions cut.
Print Assumptions room.
Print Assumptions exact_cut.
Print Assumptions required.
