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
From Joint Require Import JointFlatList WinnerHeight.
From Joint Require SoloMarker SoloUpper SoloOutside FlatFixed DepthFloor.

Definition side_only (x:list nat) := (nth 0 x 0=?0) && (0<?nth 1 x 0).

Lemma split_count qs :
  length (filter side_only qs)+length (filter (fun x=>negb (side_only x)) qs)=length qs.
Proof.
  induction qs as [|x xs ih];[reflexivity|].
  cbn [filter]. destruct (side_only x);cbn [negb length];lia.
Qed.

Theorem lower D qs read : 5<=D -> works 1 1 D qs read -> 8<=length qs.
Proof.
  intros deep ok.
  pose proof (@SoloOutside.lower D qs read deep ok) as outside.
  change (4<=length (filter side_only qs)) in outside.
  destruct (@SoloMarker.both D qs read deep ok) as
    [(x & mx & x0 & x1 & x2) (y & my & y0 & y1 & y2)].
  destruct (@DeepLower.high_line 1 1 D qs read ltac:(lia) ltac:(lia) ok)
    as (p & mp & full & _ & _ & highp).
  assert (p0:0<nth 0 p 0) by exact (proj1 (GuardLimit.full 1 p) full 0 ltac:(lia)).
  change (D+nth 0 p 0<nth 2 p 0) in highp.
  destruct (@FlatPrice.origin 1 1 D qs read ltac:(lia) ok) as (z & mz & zero).
  change (Nat.max (Nat.max 0 (nth 0 z 0)) (nth 1 z 0)=0) in zero.
  assert (nd:NoDup [x;y;p;z]).
  { repeat constructor;cbn [In];intros H;repeat destruct H as [H|H];try contradiction;
      try (subst;lia). }
  assert (sub:incl [x;y;p;z] (filter (fun s=>negb (side_only s)) qs)).
  { intros q mem. apply filter_In. split.
    - cbn [In] in mem. destruct mem as [<-|[<-|[<-|[<-|[]]]]];assumption.
    - unfold side_only. rewrite negb_true_iff,andb_false_iff,Nat.eqb_neq,Nat.ltb_ge.
      destruct mem as [<-|[<-|[<-|[<-|[]]]]];lia. }
  pose proof (NoDup_incl_length nd sub) as bound.
  cbn [length] in bound. pose proof (split_count qs). lia.
Qed.

Theorem optimal D n H : 5<=D ->
  (fixed 1 1 D n H <-> 8<=n /\ S (S D)<=H).
Proof.
  intro deep. split.
  - intros (qs & f & <- & small & ok). split.
    + exact (@lower D qs f deep ok).
    + change (SignalCap.cap 1 1 D<=H).
      apply (proj1 (SignalExact.optimum 1 1 D H)). now exists qs,f.
  - intros [count height]. now apply SoloUpper.enough.
Qed.

Theorem exact D n H : 5<=D ->
  ((exists qs (f:list nat->bool),length qs=n /\ WinnerHeight.bounded H qs /\
    forall u,vlevel_wf 3 u -> depth u=D ->
      (f (PeakStatic.answer qs u)=true <-> total 1 1 u)) <-> 8<=n /\ S (S D)<=H).
Proof.
  intro deep. rewrite <-(@optimal D n H deep).
  split;intros (qs & f & len & sm & ok);exists qs,f;
    split;[exact len| |exact len|];split;[exact sm| |exact sm|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total 1 1 D u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Print Assumptions split_count.
Print Assumptions lower.
Print Assumptions optimal.
Print Assumptions exact.
