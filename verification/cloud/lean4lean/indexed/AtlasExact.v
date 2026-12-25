(** Joint spectrum under any promise between depth exactly D and
    depth at most D. The fixed and adaptive optima use the same
    coordinate height, even when the counts differ. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel SparseGate WindowCount HiddenModel HiddenCount WinnerHeight
  JointDeepBounds AtlasBounds.
From Joint Require PeakStatic PeakMachine RangeTotal SignalCap FlatFixed DepthFloor JointBoth.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition lists h k (P:VLevel->Prop) n H :=
  exists qs (f:list nat->bool),length qs=n /\ bounded H qs /\
    forall u,vlevel_wf (width h k) u -> P u ->
      (f (PeakStatic.answer qs u)=true <-> PeakMachine.total h k u).

Definition trees h k (P:VLevel->Prop) n H :=
  exists a:machine n,JointBoth.works h k P a /\ legal H a.

Theorem spectrum h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (lists h k P n H <-> cost h k D<=n /\ SignalCap.cap h k D<=H) /\
  (trees h k P n H <-> RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H).
Proof.
  intros included ceiling. split;[|exact (proj1 (@JointBoth.rectangle h k D n H P included ceiling))].
  rewrite <-optimal.
  split;intros (qs & f & len & sm & ok);exists qs,f;
    split;[exact len| |exact len|];split;[exact sm| |exact sm|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf)
      (included _ (DepthFloor.pad_depth dep))).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok.
  - apply ok;auto.
Qed.

Theorem exchange h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (lists h k P (n+(cost h k D-RangeTotal.cost h k D)) H <-> trees h k P n H).
Proof.
  intros included ceiling.
  assert (le:RangeTotal.cost h k D<=cost h k D).
  { destruct (proj2 (optimal h k D (cost h k D) (SignalCap.cap h k D)) ltac:(lia))
      as (qs & f & len & sm & ok).
    rewrite <-len. apply (proj1 (RangeTotal.optimal h k D (length qs))).
    exists (FlatList.ask qs f). intros u wf dep. rewrite (proj1 (FlatList.plays _ _ _)).
    now apply ok. }
  rewrite (proj1 (@spectrum h k D _ H P included ceiling)),
    (proj2 (@spectrum h k D n H P included ceiling)). lia.
Qed.

Print Assumptions spectrum.
Print Assumptions exchange.
