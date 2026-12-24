(** A fixed list must include two disjoint full-marker regions,
    the origin test and all ordinary winner demands. *)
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

From Joint Require Import SignalRoute FlatList.
From Joint Require FlatPrice HeightPair FlatFixed.

Lemma distinguish h k D qs read u v : works h k D qs read ->
  vlevel_wf (width h k) u -> vlevel_wf (width h k) v ->
  depth u<=D -> depth v<=D -> total h k u -> ~total h k v ->
  exists x,In x qs /\ val x u<>val x v.
Proof.
  intros ok wf wg du dv yes no.
  assert (diff:run (ask qs read) u<>run (ask qs read) v).
  { rewrite (proj1 (plays _ _ _)),(proj1 (plays _ _ _)).
    intro eq. apply no,(ok _ wg dv). rewrite <-eq. now apply (ok _ wf du). }
  destruct (@HiddenCount.separate _ (ask qs read) v u diff) as [x [mem hit]].
  rewrite (proj2 (plays _ _ _)) in mem. now exists x.
Qed.

Lemma ordinary h k D qs read : 0<h -> width h k<D -> works h k D qs read ->
  forall t,In t (tickets h k) -> exists x,In x qs /\ sees h k t x.
Proof.
  intros pos deep ok t label.
  destruct (@RidgeWitness.classify h k collapsed pos (or_introl eq_refl)) as [no [_ yes]].
  destruct (@distinguish h k D qs read _ _ ok (fixup_ok h k t) (wall_ok h k)
    ltac:(rewrite fixup_depth;lia) ltac:(rewrite wall_depth;lia) (yes t label) no)
    as [x [mem diff]]. exists x. split;[assumption|now apply changes].
Qed.

Lemma high_line h k D qs read : 0<h -> 0<k -> works h k D qs read ->
  exists x,In x qs /\ HeightPair.separates h k D x.
Proof.
  intros pos side ok. destruct (HeightPair.scoped h k D) as [wf wg].
  destruct (HeightPair.depths h k D) as [du dv].
  destruct (@HeightPair.different h k D pos ltac:(lia)) as [yes no].
  destruct (@distinguish h k D qs read _ _ ok wf wg ltac:(lia) ltac:(lia) yes no)
    as [x [mem diff]]. exists x. split;[assumption|now apply HeightPair.region].
Qed.

Lemma no_origin h k t x : val x (peak (h+k))=0 -> ~sees h k t x.
Proof.
  intro off. destruct t as [[] [w i]].
  - pose proof (@outside_le h k (h+k) x ltac:(lia)) as le.
    assert (quiet:val x (outside h k)=0) by lia.
    intro diff. apply diff. unfold variant,outer,base,WindowWorld.change,WindowWorld.base,wrap.
    cbn [vlevel_eval]. rewrite quiet. reflexivity.
  - intro diff. apply interior in diff as [_ hot].
    pose proof (@peak_le h (h+k) x ltac:(lia)). lia.
Qed.

Lemma no_full h k x : 0<h -> val x (peak (h+k))=0 -> code h x<>repeat true h.
Proof.
  intros pos off full. pose proof (proj1 (GuardLimit.full h x) full 0 pos).
  pose proof (@peak_lower (h+k) x 0 ltac:(lia)). lia.
Qed.

Lemma remove_one (x:list nat) qs : In x qs ->
  exists rs,length qs=S (length rs) /\ forall y,In y qs -> y<>x -> In y rs.
Proof.
  intro mem. apply in_split in mem as [l [r ->]]. exists (l++r).
  split;[rewrite !length_app;cbn [length];lia|].
  intros y hit ne. rewrite in_app_iff in hit |- *. cbn [In] in hit. intuition congruence.
Qed.

Theorem combine h k D qs read : 0<h -> 0<k -> width h k<D ->
  works h k D qs read ->
  (exists x,In x qs /\ code h x=repeat true h /\ nth (h+k) x 0<D+nth 0 x 0) ->
  amount h k+3<=length qs.
Proof.
  intros pos side deep ok (p & inp & full & cheap).
  destruct (@high_line h k D qs read pos side ok) as (q & inq & fullq & _ & _ & expensive).
  destruct (@FlatPrice.origin h k D qs read ltac:(lia) ok) as (z & inz & zero).
  pose proof (@no_full h k z pos zero) as empty.
  destruct (@remove_one p qs inp) as (xs & lx & keepx).
  assert (diff:q<>p) by (intro same;subst q;lia).
  destruct (@remove_one q xs (keepx q inq diff)) as (ys & ly & keepy).
  assert (mem:In z ys) by (apply keepy;[apply keepx|];congruence).
  destruct (@remove_one z ys mem) as (zs & lz & keepz).
  assert (room:length (tickets h k)<=length zs).
  { apply (@pack_both h k zs).
    - intros w i v j x. exact (@MarkerRepair.separate h k w i v j x).
    - intros t label. destruct (@ordinary h k D qs read pos deep ok t label) as (x & hit & changed).
      exists x. split;[|assumption]. pose proof (GuardDrop.missing label changed) as missing.
      apply keepz.
      + apply keepy;[apply keepx|];congruence.
      + intro eq. subst x. exact (@no_origin h k t z zero changed). }
  rewrite MarkerCount.count in room. unfold MarkerSplit.charge. lia.
Qed.

From Joint Require DeepPoint PeakStatic.

Theorem lower h k D qs read : 0<h -> 0<k -> width h k<D ->
  works h k D qs read -> amount h k+3<=length qs.
Proof.
  intros pos side deep ok. apply (@combine h k D qs read pos side deep ok).
  destruct (@DeepPoint.demand h k D qs read pos side deep ok) as (x & mem & full & _ & bound).
  exists x. split;[assumption|]. split;[assumption|lia].
Qed.

Theorem exact h k D qs (read:list nat->bool) : 0<h -> 0<k -> width h k<D ->
  (forall u,vlevel_wf (width h k) u -> depth u=D ->
    (read (PeakStatic.answer qs u)=true <-> total h k u)) ->
  amount h k+3<=length qs.
Proof.
  intros pos side deep ok. apply (@lower h k D qs read pos side deep).
  intros u wf dep.
  specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
  rewrite FlatFixed.pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok.
Qed.

Print Assumptions distinguish.
Print Assumptions ordinary.
Print Assumptions high_line.
Print Assumptions no_origin.
Print Assumptions no_full.
Print Assumptions remove_one.
Print Assumptions combine.
Print Assumptions lower.
Print Assumptions exact.
