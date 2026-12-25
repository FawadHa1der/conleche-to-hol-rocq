(** One marker, two outside coordinates. The fixed count rises from
    fourteen to twenty-nine between depths five and six. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

From Joint Require FlatFixed JointBoth DeepEdge TwinUpper TwoLower.

(** The ceiling is sufficient. Exact-depth correctness already
    forces every one of the 29 queries. *)
Theorem optimal D n H : 6<=D ->
  (fixed 1 2 D n H <-> 29<=n /\ S (S D)<=H).
Proof.
  intro deep. split.
  - intros (qs & f & <- & small & ok). split.
    + exact (@TwoLower.lower D qs f deep ok).
    + change (SignalCap.cap 1 2 D<=H).
      apply (proj1 (SignalExact.optimum 1 2 D H)). now exists qs,f.
  - intros [count height]. now apply TwinUpper.enough.
Qed.

Definition list_price (P:VLevel->Prop) n H :=
  exists qs (f:list nat->bool),length qs=n /\ WinnerHeight.bounded H qs /\
    forall u,vlevel_wf 4 u -> P u ->
      (f (answer qs u)=true <-> total 1 2 u).

Theorem exact D n H : 6<=D ->
  (list_price (fun u=>depth u=D) n H <-> 29<=n /\ S (S D)<=H).
Proof.
  intro deep. rewrite <-(@optimal D n H deep).
  split;intros (qs & f & len & sm & ok);exists qs,f;
    split;[exact len| |exact len|];split;[exact sm| |exact sm|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total 1 2 D u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Definition tree_price (P:VLevel->Prop) n H :=
  exists a:machine n,JointBoth.works 1 2 P a /\ legal H a.

Lemma adaptive D n H P : 5<=D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (tree_price P n H <-> 13<=n /\ S (S D)<=H).
Proof.
  intros deep included cap.
  assert (count:RangeTotal.cost 1 2 D=13).
  { unfold RangeTotal.cost. rewrite (proj2 (Nat.leb_gt D (width 1 2)) ltac:(unfold width;lia)).
    reflexivity. }
  rewrite <-count. exact (proj1 (@JointBoth.rectangle 1 2 D n H P included cap)).
Qed.

(** The exact saving is sixteen queries under any intermediate
    promise, including at minimum height. *)
Theorem gap D n H (P:VLevel->Prop) : 6<=D ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (list_price P n H <-> 29<=n /\ S (S D)<=H) /\
  (tree_price P n H <-> 13<=n /\ S (S D)<=H) /\
  (list_price P (n+16) H <-> tree_price P n H).
Proof.
  intros deep included cap. pose proof (@adaptive D n H P ltac:(lia) included cap) as tree.
  assert (lists:forall m,list_price P m H <-> 29<=m /\ S (S D)<=H).
  { intro m. split.
    - intro given. apply (proj1 (@exact D m H deep)).
      destruct given as (qs & f & len & sm & ok).
      exists qs,f. split;[exact len|]. split;[exact sm|]. intros u wf allowed. apply ok;auto.
    - intro budget. destruct (proj2 (@optimal D m H deep) budget) as (qs & f & len & sm & ok).
      exists qs,f. split;[exact len|]. split;[exact sm|]. intros u wf allowed.
      apply ok;auto. }
  split;[apply lists|]. split;[exact tree|]. rewrite lists,tree. lia.
Qed.

Theorem jump n H :
  (fixed 1 2 5 n H <-> 14<=n /\ 7<=H) /\
  (fixed 1 2 6 n H <-> 29<=n /\ 8<=H) /\
  (tree_price (fun u=>depth u<=5) n H <-> 13<=n /\ 7<=H) /\
  (tree_price (fun u=>depth u<=6) n H <-> 13<=n /\ 8<=H).
Proof.
  split;[exact (@DeepEdge.optimal 1 2 n H ltac:(lia) ltac:(lia))|].
  split;[exact (@optimal 6 n H ltac:(lia))|].
  split;[apply (@adaptive 5)|apply (@adaptive 6)];intros;lia.
Qed.

Print Assumptions optimal.
Print Assumptions exact.
Print Assumptions adaptive.
Print Assumptions gap.
Print Assumptions jump.
