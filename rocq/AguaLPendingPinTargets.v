(** Reduce the pin-reader proof to the graph actually modified at
    each reachable persistent insertion. Only three layouts reference slices
    of pool words. The remaining graph observations are proved unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
  AguaLArenaExprBvarExtension AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLPendingPinUnchanged
  AguaLPendingPinResources AguaLPendingPinLiteral AguaLPendingGraphPins
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
  AguaLArenaExprBvarExtension AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLPendingPinUnchanged
  AguaLPendingPinResources AguaLPendingPinLiteral AguaLPendingGraphPins.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinTargets.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke W U add.
Definition Target c x m := match constructorKind c with
  | ExprKind => exists e, ExprObserved e m /\ ExprViewsExtend (eg x) e
  | NameKind => exists n, NameStores n m /\ NameViewsExtend (ng x) n
  | LevelKind => exists l, LevelStores l m /\ LevelGraphInvariant l /\ LevelViewsExtend (lg x) l
  | LevelsKind => exists u, UniverseListsObserved u m /\ UniverseListViewsExtend (ul x) u
end.

Theorem insert c x m t :
  Footprint c m t -> Observed x m -> Closed x -> Target c x t -> Grown x t.
Proof.
  intros F [[N L I] [Us E]] Off. unfold Target.
  destruct (constructorKind c) eqn:Kind.
  - intros (expr & After & Extend).
    pose proof (AguaLPendingPinUnchanged.names _ _ _ F _ ltac:(rewrite Kind; discriminate) N) as N2.
    pose proof (AguaLPendingPinUnchanged.levels _ _ _ F _ ltac:(rewrite Kind; discriminate) L) as L2.
    pose proof (AguaLPendingPinUnchanged.lists _ _ _ F _ ltac:(rewrite Kind; discriminate) Us) as U2.
    exists (Graphs (ng x) (lg x) (ul x) expr). split.
    + split; [constructor; [exact N2|exact L2|exact I]|exact (conj U2 After)].
    + split; [exact Off|].
      split; [exact (fun _ _ V => V)|split; [exact (fun _ _ _ V => V)|split; [exact (fun _ _ V => V)|exact Extend]]].
  - intros (nm & After & Extend).
    pose proof (AguaLPendingPinUnchanged.levels _ _ _ F _ ltac:(rewrite Kind; discriminate) L) as L2.
    pose proof (AguaLPendingPinUnchanged.lists _ _ _ F _ ltac:(rewrite Kind; discriminate) Us) as U2.
    pose proof (AguaLPendingPinUnchanged.expressions _ _ _ F _ ltac:(rewrite Kind; discriminate) E) as E2.
    exists (Graphs nm (lg x) (ul x) (eg x)). split.
    + split; [constructor; [exact After|exact L2|exact I]|exact (conj U2 E2)].
    + split; [exact Off|].
      split; [exact Extend|split; [exact (fun _ _ _ V => V)|split; [exact (fun _ _ V => V)|exact (fun _ _ V => V)]]].
  - intros (lv & After & Invariant & Extend).
    pose proof (AguaLPendingPinUnchanged.names _ _ _ F _ ltac:(rewrite Kind; discriminate) N) as N2.
    pose proof (AguaLPendingPinUnchanged.lists _ _ _ F _ ltac:(rewrite Kind; discriminate) Us) as U2.
    pose proof (AguaLPendingPinUnchanged.expressions _ _ _ F _ ltac:(rewrite Kind; discriminate) E) as E2.
    exists (Graphs (ng x) lv (ul x) (eg x)). split.
    + split; [constructor; [exact N2|exact After|exact Invariant]|exact (conj U2 E2)].
    + split; [exact (AguaLPendingPinUnchanged.closed _ _ _ F _ _ L Off After)|].
      split; [exact (fun _ _ V => V)|split; [exact Extend|split; [exact (fun _ _ V => V)|exact (fun _ _ V => V)]]].
  - intros (us & After & Extend).
    pose proof (AguaLPendingPinUnchanged.names _ _ _ F _ ltac:(rewrite Kind; discriminate) N) as N2.
    pose proof (AguaLPendingPinUnchanged.levels _ _ _ F _ ltac:(rewrite Kind; discriminate) L) as L2.
    pose proof (AguaLPendingPinUnchanged.expressions _ _ _ F _ ltac:(rewrite Kind; discriminate) E) as E2.
    exists (Graphs (ng x) (lg x) us (eg x)). split.
    + split; [constructor; [exact N2|exact L2|exact I]|exact (conj After E2)].
    + split; [exact Off|].
      split; [exact (fun _ _ V => V)|split; [exact (fun _ _ _ V => V)|split; [exact Extend|exact (fun _ _ V => V)]]].
Qed.

Definition Targets x fuel initial :=
  forall owner k outputs c args s tail replies t y,
    site fuel initial owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
    Resources (heap s) -> Observed y (heap s) -> Closed y -> Grows x y ->
    Bound c (heap t) /\ Target c y (heap t).

Theorem leaves x fuel initial : Targets x fuel initial -> Leaves x fuel initial.
Proof.
  intros Support owner k outputs f args s tail replies t Member Path Args Run
    [Live (y & Before & Off & Grow)].
  destruct (covers _ Member) as [c Same]. subst f.
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as F.
  destruct (Support _ _ _ _ _ _ _ _ _ y Path Args Run Live Before Off Grow) as [B T].
  split; [exact (resources _ _ _ F Live B)|].
  destruct (insert _ _ _ _ F Before Off T) as (z & After & New & More).
  exists z. exact (conj After (conj New (AguaLPendingGraphState.trans x y z Grow More))).
Qed.

End AguaLPendingPinTargets.
Print Assumptions AguaLPendingPinTargets.insert
  AguaLPendingPinTargets.leaves.
