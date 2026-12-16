(** Prepare the installed graph on the same heap and declaration list
    as the pending worker. No extra growth premise for par_compact. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPreparedSourceRows AguaLInstallationCount AguaCheckerSourceProgram
  AguaLPendingPhysicalBounds AguaLPendingRowPersistent AguaLPendingReady
  AguaLPendingGraphState AguaLPendingPinResources AguaLPendingGraphPins
  AguaLPendingGraphFold AguaLPendingGraphCompact AguaLPendingGraphWalk.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPreparedSourceRows AguaLPendingGraphState AguaLPendingPinResources.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphInstall.

Local Opaque AguaCheckerSourceProgram exec invoke W U preparedDecls abiFuelM.

Definition Sites levels base len :=
  forall x fuel first pv pinned,
    lg x = levels -> Observed x base -> Closed x ->
    abiFuelM = Datatypes.S fuel -> heap first = base ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "intern_all_pins" [] first = Ok (pv,pinned) ->
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) ->
    AguaLPendingGraphPins.Leaves x fuel base /\
    (Resources (heap pinned) ->
     forall y, Observed y (heap pinned) -> Closed y -> Grows x y ->
       AguaLPendingGraphFold.Steps y 0 len (W 0) (heap pinned)).

Theorem installed input user levels base m count :
  AguaLPendingReady.Prepared input user levels base m count ->
  Resources base -> Sites levels base (List.length (preparedDecls user)) ->
  AguaLPendingGraphWalk.Installed levels base m.
Proof.
  intros (names & lists & graph & raw & k & signal & first & last &
     _ & Shared & Us & Es & Rows & Flag & _ & _ & Depth & _ & Start & Finish & Run)
    Ready Rules.
  subst base.
  set (x := Graphs names levels lists graph).
  assert (Obs : Observed x (heap first)).
  { exact (conj (constructed_state_invariant _ _ _ Shared) (conj Us Es)). }
  assert (Off : Closed x).
  { unfold Closed. rewrite <- (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ (proj1 Obs)))).
    unfold AguaLPendingRowPersistent.Closed, AguaLPendingPhysicalBounds.Closed in Flag.
    rewrite Flag, X64Words.eqb_refl. reflexivity. }
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 Rows) Run)
    as (pv & pinned & acc & folded & packed & compacted &
        Intern & Count & _ & Order & _ & Pack & Last).
  destruct (Rules x k first pv pinned eq_refl Obs Off Depth eq_refl Intern Count)
    as [Leaves Each].
  destruct (AguaLPendingGraphPins.intern x k first pv pinned Obs Off Ready Leaves Intern)
    as [Capacity (y & Enter & Shut & AfterPins)].
  destruct (AguaLPendingGraphFold.install _ _ _ _ _ _ Order y Enter Shut
    (Each Capacity y Enter Shut AfterPins)) as (z & ObservedZ & ClosedZ & AfterFold).
  exists x. split; [reflexivity|]. split; [exact Obs|].
  rewrite <- Finish, Last. cbn [heap setLocs setLoc].
  exists z. split.
  - exact (AguaLPendingGraphCompact.keep _ _ _ _ _ _ Pack ObservedZ).
  - exact (conj ClosedZ (AguaLPendingGraphState.trans _ _ _ AfterPins AfterFold)).
Qed.

End AguaLPendingGraphInstall.
Print Assumptions AguaLPendingGraphInstall.installed.
