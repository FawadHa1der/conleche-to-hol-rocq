From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum SupportWeight WinnerErase WinnerFocus WindowCount WindowGuard
  WindowWorld BlindRowMachine MarkerWorld PeakCuts HiddenModel HiddenCount
  SignalRoute FlatList.
From Joint Require PeakStatic PeakMachine RidgeGate FilterHit GuardDrop GuardLimit MarkerRepair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation low h k := (S (width h k)).
Local Abbreviation high h k := (S (S (width h k))).

From Joint Require DeepPoint DeepLower FlatPrice HeightPair SignalExact SignalCap MarkerSplit.
From Joint Require WinnerPeak WinnerCount PeakBatch DepthFloor SupportLadder PeakRepair.
From Joint Require Import WinnerPeak.

Local Abbreviation b h := (S (width h 1)).
Local Abbreviation c h := (S (S (width h 1))).
Local Abbreviation t h := (VLParam (h+1)).
Local Abbreviation y h := (outside h 1).
Local Abbreviation inc := DeepPoint.add.
Local Abbreviation full h := (repeat true h).
Local Abbreviation p h := (GuardLimit.point h).

From Joint Require Import OneBox.
From Joint Require OnePrice OneHigh OnePack OneSide OneUpper FlatFixed DepthFloor.

Lemma separate h i j x :
  In i (positions (full h)) -> In j (positions (full h)) ->
  OneHigh.unique h i x -> OneHigh.unique h j x -> i=j.
Proof.
  intros il jl hi hj. unfold OneHigh.unique in *.
  pose proof (WinnerFocus.size il) as li. rewrite repeat_length in li.
  pose proof (WinnerFocus.size jl) as lj. rewrite repeat_length in lj.
  destruct (Nat.eq_dec i j) as [eq|ne];[exact eq|].
  pose proof (proj2 (proj2 (WinnerPeak.bounds h i x)) hi).
  pose proof (@WinnerPeak.included h j i x li ne). lia.
Qed.

Lemma many h D qs read : 0<h -> c h<=D -> works h 1 D qs read ->
  h+1<=length (filter (OnePack.mark h D) qs).
Proof.
  intros pos deep ok.
  destruct (@OnePrice.price_pair h D qs read pos deep ok) as (p0 & mem & live & short & tiny).
  assert (used:In p0 (filter (OnePack.mark h D) qs)).
  { apply filter_In. split;[exact mem|now apply OnePack.mark_on]. }
  destruct (@DeepLower.remove_one _ _ used) as (xs & len & keep).
  assert (cnt:length (positions (full h))<=length xs).
  { apply (@WinnerCount.pack _ _ (OneHigh.unique h) _ (WinnerFocus.fresh _)).
    - intros i j x il jl. exact (@separate h i j x il jl).
    - intros i il. destruct (@OneHigh.probe h D qs read i pos deep ok il)
        as (x & mx & mask & zero & big & single).
      exists x. split;[|exact single]. apply keep.
      + apply filter_In. split;[exact mx|]. apply OnePack.mark_on. split;[exact mask|lia].
      + intro eq. subst x. lia. }
  rewrite WinnerFocus.number,SupportLadder.full in cnt. lia.
Qed.

Theorem lower h D qs read : 0<h -> c h<=D -> works h 1 D qs read ->
  MarkerSplit.charge h 1+h+4<=length qs.
Proof.
  intros pos deep ok. apply (@OnePack.combine h D qs read pos deep ok).
  - exact (@many h D qs read pos deep ok).
  - exact (@OneSide.pair h D qs read pos deep ok).
Qed.

Theorem optimal h D n H : 0<h -> c h<=D ->
  (JointFlatList.fixed h 1 D n H <-> MarkerSplit.charge h 1+h+4<=n /\ S (S D)<=H).
Proof.
  intros pos deep. split.
  - intros (qs & f & <- & small & ok). split.
    + exact (@lower h D qs f pos deep ok).
    + assert (cap:SignalCap.cap h 1 D=S (S D)).
      { unfold SignalCap.cap. destruct (Nat.eqb_spec h 0),(Nat.eqb_spec (h+1) 1);auto;lia. }
      rewrite <-cap. apply (proj1 (SignalExact.optimum h 1 D H)). now exists qs,f.
  - intros [count height]. now apply OneUpper.enough.
Qed.

Theorem exact h D n H : 0<h -> c h<=D ->
  ((exists qs (f:list nat->bool),length qs=n /\ WinnerHeight.bounded H qs /\
    forall u,vlevel_wf (width h 1) u -> depth u=D ->
      (f (PeakStatic.answer qs u)=true <-> total h 1 u)) <->
    MarkerSplit.charge h 1+h+4<=n /\ S (S D)<=H).
Proof.
  intros pos deep. rewrite <-(@optimal h D n H pos deep).
  split;intros (qs & f & len & sm & ok);exists qs,f;
    split;[exact len| |exact len|];split;[exact sm| |exact sm|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total h 1 D u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Print Assumptions separate.
Print Assumptions many.
Print Assumptions lower.
Print Assumptions optimal.
Print Assumptions exact.
