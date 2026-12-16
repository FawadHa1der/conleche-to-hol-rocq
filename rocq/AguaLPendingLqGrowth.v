(** Compose independently witnessed graph extensions. The middle
    expression, list and name graphs need not be definitionally equal.
    Their complete views are forced by observation of the same heap.
    The level graph index is shared, retaining column metadata. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant
  AguaLArenaNameGraphExtension AguaLArenaNameMemoryReadback
  AguaLArenaUniverseListReadback AguaLArenaExprPhysicalReadback
  AguaLPendingReadbackGrowth AguaLPendingWorker AguaLPendingReady
  AguaLPendingCoreCalls AguaLPendingRichQueue AguaLPendingDecode
  AguaLPendingValueCalls CachedState.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant
  AguaLArenaNameGraphExtension AguaLArenaNameMemoryReadback
  AguaLArenaUniverseListReadback AguaLArenaExprPhysicalReadback
  AguaLPendingReadbackGrowth AguaLPendingWorker AguaLPendingReady
  AguaLPendingCoreCalls AguaLPendingRichQueue AguaLPendingDecode
  AguaLPendingValueCalls.
Unset Implicit Arguments.
Module AguaLPendingLqGrowth.

Lemma same_names first second levels m :
  NameLevelInvariant first levels m -> NameLevelInvariant second levels m ->
  NameViewsExtend first second.
Proof.
  intros Old New h node View.
  rewrite <- (name_view_readback _ _ h (proj1 (invariant_names _ _ _ New))),
    (name_view_readback _ _ h (proj1 (invariant_names _ _ _ Old))). exact View.
Qed.

Lemma lift_names first m second t old fresh :
  Extends first m second t ->
  NameLevelInvariant old first m -> NameLevelInvariant fresh second t ->
  NameViewsExtend old fresh.
Proof.
  intros (a & b & _ & _ & _ & _ & A & B & _ & _ & _ & _ & Extend & _)
    Old New h node View.
  exact (same_names _ _ _ _ B New _ _ (Extend _ _ (same_names _ _ _ _ Old A _ _ View))).
Qed.

Theorem compose levels base first m second t :
  Extends levels base first m -> Extends first m second t ->
  Extends levels base second t.
Proof.
  intros (a & b & us & vs & g & h & A & B & Us & Vs & G & H & AB & First & UV & GH)
    (c & d & ws & xs & i & j & C & D & Ws & Xs & Is & Js & CD & Last & WX & IJ).
  exists a,d,us,xs,g,j. split; [exact A|]. split; [exact D|].
  split; [exact Us|]. split; [exact Xs|]. split; [exact G|]. split; [exact Js|].
  split.
  - intros x v Read. exact (CD _ _ (same_names _ _ _ _ B C _ _ (AB _ _ Read))).
  - split.
    + intros x v size Read. exact (Last _ _ _ (First _ _ _ Read)).
    + split.
      * intros x v Read. apply (WX x v).
        rewrite <- (universe_list_view_readback _ _ x Ws),
          (universe_list_view_readback _ _ x Vs). exact (UV _ _ Read).
      * intros x v Read. apply (IJ x v).
        rewrite <- (expr_view_readback _ _ x Is), (expr_view_readback _ _ x H).
        exact (GH _ _ Read).
Qed.

Theorem recover levels base later m ds pc entry s (R : mem -> CachedState.CState -> Prop) :
  RowsAt levels base ds pc -> at_position ds pc entry ->
  Extends levels base later m -> R m s ->
  Inv R PhysicalExpr entry (vg pc) m s.
Proof.
  intros Rows Position Growth Cache.
  destruct (AguaLPendingReady.inputs _ _ _ _ _ Rows Position) as
    [(ty & Ty & RichTy) (body & Body & RichBody)].
  destruct (AguaLPendingReadbackGrowth.observed _ _ _ _ Growth) as (graph & _ & _ & State & _).
  split; [exact Cache|]. split.
  - exists later,ty. exact (conj (invariant_levels _ _ _ State)
      (conj (AguaLPendingReadbackGrowth.expression _ _ _ _ _ _ Growth Ty) RichTy)).
  - exists later,body. exact (conj (invariant_levels _ _ _ State)
      (conj (AguaLPendingReadbackGrowth.expression _ _ _ _ _ _ Growth Body) RichBody)).
Qed.
End AguaLPendingLqGrowth.
Print Assumptions
  AguaLPendingLqGrowth.same_names
  AguaLPendingLqGrowth.lift_names
  AguaLPendingLqGrowth.compose
  AguaLPendingLqGrowth.recover.
