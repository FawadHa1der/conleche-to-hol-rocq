(** Reserve a full mask for the dropped floor, the disjoint
    ordinary masks for the A edits, and a separate origin probe.
    All proof inputs have successor depth at most U+1. *)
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

From Joint Require Import RidgeWitness.

Lemma extra h k qs :
  (exists ys, In ys qs /\ code h ys=repeat true h) ->
  (forall t, In t (tickets h k) -> exists xs, In xs qs /\ sees h k t xs) ->
  S (amount h k)<=length qs.
Proof.
  intros (ys & mem & full) all. apply in_split in mem as [l [r ->]].
  assert (room : length (tickets h k)<=length (l++r)).
  { apply (@pack_both h k (l++r)).
    - intros w i v j xs. exact (@MarkerRepair.separate h k w i v j xs).
    - intros t hit. destruct (all t hit) as [xs [inside changed]].
      exists xs. split;[|assumption]. rewrite in_app_iff in inside |- *. cbn [In] in inside.
      destruct inside as [a|[<-|b]];[auto| |auto].
      exfalso. exact ((GuardDrop.missing hit changed) full). }
  rewrite MarkerCount.count,length_app in room. rewrite length_app. cbn [length].
  unfold MarkerSplit.charge. lia.
Qed.

Section Lower.
Variables (h k D n:nat) (a:machine n) (P:VEnv -> Prop).
Hypothesis pos : 0<h.
Hypothesis room : bcut h k<=D.
Hypothesis choice : goal h k P.
Hypothesis ok : forall u, vlevel_wf (width h k) u -> depth u<=D ->
  (run a u=true <-> P (env (h+k) u (out h k))).

Lemma needed u : vlevel_wf (width h k) u -> depth u<=bcut h k ->
  below_wall h k u -> (forall xs, 0<val xs (wall h k) -> 0<val xs u) ->
  P (env (h+k) u (out h k)) ->
  exists xs, In xs (GuardBudget.probes a (wall h k)) /\ val xs u<>val xs (wall h k).
Proof.
  intros wf dep low stays yes.
  assert (hit : run a u=true) by (apply (@ok _ wf ltac:(lia)),yes).
  apply (@GuardBudget.saving n a (wall h k) u (GuardRaise.shift u) low).
  - intros xs high. symmetry. apply GuardRaise.unchanged,stays,high.
  - rewrite hit. intro eq. apply (proj1 (@RidgeWitness.classify h k P pos choice)).
    apply (@ok _ (wall_ok h k) ltac:(rewrite wall_depth;exact room)). now symmetry.
  - rewrite hit. intro eq. apply (@GuardRaise.fails h k u P choice wf).
    apply (@ok _ (GuardRaise.scoped wf));[|now symmetry].
    unfold GuardRaise.shift. cbn [depth]. lia.
Qed.

Theorem lower : amount h k+2<=n.
Proof.
  destruct (@RidgeWitness.classify h k P pos choice) as [_ [drop yes]].
  assert (saved : S (amount h k)<=length (GuardBudget.probes a (wall h k))).
  { apply extra.
    - assert (live_drop:forall xs,0<val xs (wall h k) -> 0<val xs (GuardDrop.drop h k)).
      { intros xs high. exact (@GuardRaise.extra h k xs pos (@positive h k xs pos high)). }
      destruct (@needed _ (GuardDrop.scoped h k) ltac:(rewrite PeakCuts.shallow;lia)
        (@under_drop h k pos) live_drop drop) as [ys [mem diff]].
      exists ys. split;[assumption|now apply (@full_drop h k ys)].
    - intros t label.
      destruct (@needed _ (fixup_ok h k t) ltac:(rewrite fixup_depth;lia)
        (@under h k t pos) (fun xs=>@live h k t xs pos) (yes t label)) as [xs [mem diff]].
      exists xs. split;[assumption|now apply changes]. }
  rewrite GuardBudget.size in saved. lia.
Qed.
End Lower.

Print Assumptions extra.
Print Assumptions needed.
Print Assumptions lower.
