(** The hard numerical instances at the last cut can be compressed
    by erasing a branch guarded by the empty outside window. *)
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

Definition threshold h k := if k=?0 then width h k else S (width h k).

(** Each instance has a representative with identical answers on all
    queries. The machine may still query the original instance. *)
Definition fits h k u := exists v, vlevel_wf (width h k) v /\
  depth v<=threshold h k /\ (forall xs, val xs v=val xs u).

Lemma direct h k u : vlevel_wf (width h k) u -> depth u<=threshold h k -> fits h k u.
Proof. intros. exists u. repeat split;auto. Qed.

Lemma combine h k u v : fits h k u -> fits h k v -> fits h k (VLMax u v).
Proof.
  intros (x & wx & dx & ex) (y & wy & dy & ey).
  exists (VLMax x y). split;[exact (conj wx wy)|]. cbn [depth vlevel_eval].
  split;[lia|intro xs;now rewrite ex,ey].
Qed.

Lemma erase h k x y :
  vlevel_wf (width h k) (VLMax (VLIMax x (outside h k)) y) ->
  depth x<=bcut h k -> depth y<=S h ->
  fits h k (VLMax (VLIMax x (outside h k)) y).
Proof.
  intros wf dx dy. destruct k as [|k].
  - exists (VLMax VLZero y). split;[exact (conj I (proj2 wf))|].
    split;[cbn [depth];unfold threshold,width;cbn;lia|reflexivity].
  - apply direct;[assumption|]. cbn [depth]. rewrite outer0.
    unfold threshold,width in *. cbn [Nat.eqb]. lia.
Qed.

Lemma short_drop h k : fits h k (GuardDrop.drop h k).
Proof.
  apply erase;[apply GuardDrop.scoped|rewrite price;lia|rewrite price;lia].
Qed.

Lemma short_wire h k : fits h k (wire h k).
Proof.
  apply direct.
  - exact (proj2 (proj1 (formed h k (false,([],0))))).
  - unfold wire. rewrite gates. cbn [depth]. lia.
Qed.

Lemma short_ref h k : fits h k (ref h k).
Proof. apply combine;[apply short_drop|apply short_wire]. Qed.

Lemma short_change h k t : fits h k (change h k t).
Proof.
  pose proof (proj2 (formed h k t)) as wf.
  destruct t as [[] [w i]];apply combine;try apply short_wire.
  - apply erase;[exact (proj1 wf)|rewrite DepthFloor.edited;lia|rewrite price;lia].
  - apply erase;[exact (proj1 wf)|rewrite price;lia|rewrite DepthFloor.edited;lia].
Qed.

Lemma short_shift h k u : fits h k u -> fits h k (GuardRaise.shift u).
Proof.
  intro wf. apply combine;[|assumption]. apply direct;[exact I|].
  cbn [depth]. unfold threshold,width. destruct (k=?0);lia.
Qed.

Lemma transfer h k D n (a:machine n) :
  threshold h k<=D ->
  (forall u, vlevel_wf (width h k) u -> depth u<=D -> (run a u=true <-> top h k u)) ->
  forall u, vlevel_wf (width h k) u -> fits h k u -> (run a u=true <-> top h k u).
Proof.
  intros room ok u wf (v & valid & cap & eq).
  assert (same : run a u=run a v).
  { destruct (Bool.bool_dec (run a u) (run a v)) as [yes|ne];[assumption|].
    destruct (HiddenCount.separate ne) as (xs & _ & diff). exfalso.
    apply diff. symmetry. apply eq. }
  rewrite same,(ok v valid ltac:(lia)). unfold top.
  rewrite (@PeakSpectrum.spectrum h k v valid),(@PeakSpectrum.spectrum h k u wf).
  unfold hit,leap. setoid_rewrite eq. reflexivity.
Qed.

Lemma budget h k qs : 0<h ->
  (forall u, vlevel_wf (width h k) u -> fits h k u ->
    (forall xs, val xs u<=val xs (ref h k)) ->
    (forall xs, 0<val xs (ref h k) -> 0<val xs u) ->
    PeakLower.last h k u -> exists xs, In xs qs /\ val xs u<>val xs (ref h k)) ->
  PeakLower.cost h k <= length qs.
Proof.
  intros pos sep. apply PeakPack.count.
  - apply sep;[apply GuardDrop.scoped|apply short_drop| | |apply dropped].
    + intro xs. unfold ref. cbn [vlevel_eval]. lia.
    + intros. apply positive;assumption.
  - intros t mem. apply sep;[exact (proj2 (formed h k t))|apply short_change|apply below| |].
    + intros. apply unchanged;assumption.
    + exists (PeakBatch.ask h k t). now apply PeakRepair.repair.
Qed.

Theorem required h k D n (a:machine n) : 0<h -> threshold h k<=D ->
  (forall u, vlevel_wf (width h k) u -> depth u<=D -> (run a u=true <-> top h k u)) ->
  S (PeakLower.cost h k)<=n.
Proof.
  intros pos deep sol. pose proof (@transfer h k D n a deep sol) as ok.
  assert (no : run a (ref h k)<>true).
  { intro yes. pose proof (proj1 (formed h k (false,([],0)))) as wf.
    apply (@misses h k). apply (@top_iff h k _ wf). now apply (ok _ wf (short_ref h k)). }
  assert (room : PeakLower.cost h k <= Nat.pred n).
  { rewrite <-(GuardBudget.size a (ref h k)). apply budget;[assumption|].
    intros u wf small le agree test.
    assert (result : run a u=true) by (apply (ok u wf small);now apply lower).
    apply (@GuardBudget.saving n a _ _ (GuardRaise.shift u));[assumption| |congruence|].
    - intros xs live. symmetry. apply GuardRaise.unchanged,agree,live.
    - intro eq. rewrite eq in result. pose proof (GuardRaise.scoped wf) as ws.
      apply (ok _ ws (short_shift small)) in result. apply (@top_iff h k _ ws) in result.
      exact (@GuardRaise.fails h k u (GuardRank.rank h k) (or_intror eq_refl) wf (proj1 result)). }
  unfold PeakLower.cost in *. lia.
Qed.

Print Assumptions direct.
Print Assumptions combine.
Print Assumptions erase.
Print Assumptions short_drop.
Print Assumptions short_wire.
Print Assumptions short_ref.
Print Assumptions short_change.
Print Assumptions short_shift.
Print Assumptions transfer.
Print Assumptions budget.
Print Assumptions required.
