(** The same pin run must supply its level children and preserve
    installation effects at the very same pinned heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLArenaLevelScratchInvariant AguaLPreparedSourceRows AguaCheckerSourceProgram
  AguaLPendingReady AguaLPendingDriver AguaLPendingVisits AguaLPendingReadbackGrowth
  AguaLPendingGraphState AguaLPendingGraphConflict AguaLPendingPinResources
  AguaLPendingGraphPins AguaLPendingGraphFold AguaLPendingGraphWalk
  AguaLPendingPinResidual AguaLPendingPinNamesLevels AguaLPendingGraphInstall
  AguaLPendingWorkerLoaded AguaLPendingSliceOwners AguaLPendingOrderedWalk AguaLPendingPinSeven AguaLPendingGraphTargets AguaLPendingPinSites AguaLPendingPinChildren.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLArenaLevelScratchInvariant AguaLPreparedSourceRows AguaLPendingGraphState
  AguaLPendingPinResources AguaLPendingVisits AguaLPendingReadbackGrowth.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingChildSites.
Local Opaque AguaCheckerSourceProgram exec invoke W U abiFuelM.
Definition Sites levels base len :=
  forall x fuel first pv pinned,
    lg x = levels -> Observed x base -> Closed x ->
    abiFuelM = Datatypes.S fuel -> heap first = base ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "intern_all_pins" [] first = Ok (pv,pinned) ->
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) ->
    AguaLPendingPinChildren.Remaining x fuel base /\
    (Resources (heap pinned) ->
     forall y, Observed y (heap pinned) -> Closed y -> Grows x y ->
       AguaLPendingGraphFold.Steps y 0 len (W 0) (heap pinned)).

Theorem sufficient levels base len :
  Sites levels base len -> AguaLPendingPinSites.Sites levels base len.
Proof.
  intros Rules x fuel first pv pinned At Obs Off Depth Start Call Count.
  destruct (Rules x fuel first pv pinned At Obs Off Depth Start Call Count) as [Pins Steps].
  exact (conj (AguaLPendingPinChildren.sufficient _ _ _ Pins) Steps).
Qed.
End AguaLPendingChildSites.
Print Assumptions AguaLPendingChildSites.sufficient.
