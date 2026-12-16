(** The prepared graph is closed at pin insertion. At each actual
    pending worker entry the level graph has its scratch tier open.
    Use the same installation witness in both places. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLArenaLevelScratchInvariant AguaLPreparedSourceRows AguaCheckerSourceProgram
  AguaLPendingReady AguaLPendingDriver AguaLPendingVisits AguaLPendingReadbackGrowth
  AguaLPendingGraphState AguaLPendingGraphConflict AguaLPendingPinResources
  AguaLPendingGraphPins AguaLPendingGraphFold AguaLPendingGraphWalk
  AguaLPendingPinResidual AguaLPendingPinNamesLevels AguaLPendingGraphInstall
  AguaLPendingWorkerLoaded AguaLPendingSliceOwners AguaLPendingOrderedWalk.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLArenaLevelScratchInvariant AguaLPreparedSourceRows AguaLPendingGraphState
  AguaLPendingPinResources AguaLPendingVisits AguaLPendingReadbackGrowth.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphTargets.

Lemma open_flag : negb (X64Words.eqb (W 1) (W 0)) = true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke W U preparedDecls abiFuelM.

(** Only the three name and five level constructors still need
    graph updates at reached pin sites. The resource, literal and
    universe-list checks are consequences of the concrete execution. *)
Definition Sites levels base len :=
  forall x fuel first pv pinned,
    lg x = levels -> Observed x base -> Closed x ->
    abiFuelM = Datatypes.S fuel -> heap first = base ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "intern_all_pins" [] first = Ok (pv,pinned) ->
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) ->
    AguaLPendingPinNamesLevels.NamesLevels x fuel base /\
    (Resources (heap pinned) ->
     forall y, Observed y (heap pinned) -> Closed y -> Grows x y ->
       AguaLPendingGraphFold.Steps y 0 len (W 0) (heap pinned)).

Lemma sufficient levels base len :
  Sites levels base len -> AguaLPendingGraphInstall.Sites levels base len.
Proof.
  intros All x fuel first pv pinned At Obs Off Depth Start Call Count.
  destruct (All x fuel first pv pinned At Obs Off Depth Start Call Count) as [Targets Steps].
  split; [|exact Steps].
  exact (AguaLPendingPinResidual.leaves x fuel base
    (AguaLPendingPinNamesLevels.residual x fuel base Targets)).
Qed.

(** A successful first visit has no preceding worker. For a later
    visit only the offsets of the remaining persistent insertions at
    phase A need checking, on rows that are live at handoff. *)
Theorem entry input pins levels base m count last j pc v g k s t :
  AguaLPendingGraphWalk.Installed levels base m ->
  AguaLPendingDriver.Handoff input pins m count ->
  (j = 0 \/ AguaLPendingSliceOwners.Remaining input pins m) ->
  Visit m count last j pc v g k s t ->
  exists later, Extends levels base later (heap s) /\
    LevelScratchInvariant later /\ levelScratchOpen later = true.
Proof.
  intros (x & <- & Obs & y & Installed & Off & Growth) Hand Need Event.
  assert (Rows : j = 0 \/ AguaLPendingWorkerLoaded.LowRows m).
  { destruct Need as [First|Rest].
    - left. exact First.
    - right. exact (AguaLPendingSliceOwners.rows input pins m count Hand Rest). }
  destruct (AguaLPendingWorkerLoaded.visit y input pins m count last j pc v g k s t
    Hand Installed Off Rows Event) as (z & After & Next & Inv).
  exists (lg z). split.
  - exists (ng x),(ng z),(ul x),(ul z),(eg x),(eg z).
    destruct Obs as [B [BL BE]]. destruct After as [A [AL AE]].
    exact (conj B (conj A (conj BL (conj AL (conj BE
      (conj AE (AguaLPendingGraphState.trans x y z Growth Next))))))).
  - split; [exact Inv|].
    rewrite <- (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ (proj1 After)))).
    rewrite (AguaLPendingGraphConflict.visit_open _ _ _ _ _ _ _ _ _ _ Event).
    exact open_flag.
Qed.

(** Supply the graph conjunct of the ordered worker simulation.
    Neither an earlier-worker postcondition nor a closed constructor
    history at the worker entry is required. The residual [Calls]
    still concerns the concrete successful inference and conversion. *)
Theorem remaining input pins m count last user levels base entries mode fe :
  AguaLPendingDriver.Handoff input pins m count ->
  AguaLPendingReady.Prepared input user levels base m count ->
  Resources base ->
  Sites levels base (List.length (preparedDecls user)) ->
  (1 < Z.to_nat (U count) -> AguaLPendingSliceOwners.Remaining input pins m) ->
  AguaLPendingGraphWalk.Calls input m count last user levels base entries mode fe ->
  AguaLPendingOrderedWalk.Remaining input m count last user levels base entries mode fe.
Proof.
  intros Hand Ready Pool Rules Prior Calls.
  pose proof (AguaLPendingGraphInstall.installed input user levels base m count Ready Pool
    (sufficient _ _ _ Rules)) as Installed.
  intros j pc e v g k s t f Bound At Found Pos Prep Rows Event Flow.
  split.
  - assert (Need : j = 0 \/ AguaLPendingSliceOwners.Remaining input pins m).
    { destruct j as [|j]; [now left|right]. apply Prior. lia. }
    destruct (entry input pins levels base m count last j pc v g k s t
      Installed Hand Need Event) as (later & Growth & _).
    exists later. exact Growth.
  - exact (Calls j pc e v g k s t f Bound At Found Pos Prep Rows Event Flow).
Qed.
End AguaLPendingGraphTargets.
Print Assumptions AguaLPendingGraphTargets.sufficient AguaLPendingGraphTargets.entry
  AguaLPendingGraphTargets.remaining.
