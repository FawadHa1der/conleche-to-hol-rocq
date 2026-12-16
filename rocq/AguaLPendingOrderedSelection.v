(** Pin the worker chain to the records selected from the actual source
    installation. No simulation is needed for the record positions,
    groups or visibility criterion. Reaching checkDecls additionally
    requires the actual installation, visibility and ordered worker
    correspondences in the final restricted environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import AguaLPendingPinResources Syntax SourceIndex CachedInstallDriver CachedPending
  X64Words AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingFrontend AguaLPendingLinked AguaLPendingRichQueue AguaLPendingReady
  AguaLPendingPhysicalZero AguaLPendingLevelMemo AguaLPendingOrderedWalk
  AguaLPendingSourceOrder AguaLPendingExactQueue.
Import ListNotations X64Words AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingSourceOrder AguaLPendingExactQueue
  AguaLPendingLevelMemo AguaLPendingOrderedWalk CachedInstallDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOrderedSelection.

Local Opaque preparedDecls U W install queueOf CachedPending.walk.

Theorem selected_pool input pins m count last :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PendingRun m count last ->
  let queue := queueOf m (Z.to_nat (U count)) in
  exists user levels base entries,
    AguaLPendingPinResources.Resources base /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    PendR m queue /\ aligned (preparedDecls user) queue entries /\
    map CachedPending.position entries = indices 0 (preparedDecls user) /\
    forall immediate p, install immediate (preparedDecls user) initial = inr p ->
      map key entries = map key (pendingChecks p) /\
      (entries = pendingChecks p <-> Forall (ViewAt immediate (preparedDecls user)) queue) /\
      (forall mode, Forall (ViewAt immediate (preparedDecls user)) queue ->
        AguaLPendingOrderedWalk.Remaining input m count last user levels base entries
          mode (environment p) ->
        checkDecls immediate mode (preparedDecls user) =
          inr (SourceIndex.environment (environment p))).
Proof.
  intros Small Hand Run. cbv zeta.
  destruct (AguaLPendingLinked.handoff _ _ _ _
    (AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand) Hand) as (_ & _ & Related & _).
  destruct (AguaLPendingPhysicalZero.reduce_pool _ _ _ _ _ Small Hand Run)
    as (user & levels & base & entries & PoolAt & Parse & Ready & Pin & Align & _).
  destruct (exact_selection _ _ _ _ _ _ _ _ Ready Related Align) as [Positions All].
  exists user,levels,base,entries. split; [exact PoolAt|]. split; [exact Parse|]. split; [exact Ready|].
  split; [exact Pin|]. split; [exact Related|]. split; [exact Align|].
  split; [exact Positions|]. intros immediate p Install.
  destruct (All _ _ Install) as [Keys Same].
  split; [exact Keys|]. split; [exact Same|]. intros mode Views Sim.
  pose proof (AguaLPendingOrderedWalk.walk _ _ _ _ _ _ _ _ _ _ _
    Hand Run Ready Pin Related Align Sim) as Walk.
  unfold checkDecls. rewrite Install, <- (proj2 Same Views), Walk. reflexivity.
Qed.

Theorem selected input pins m count last :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PendingRun m count last ->
  let queue := queueOf m (Z.to_nat (U count)) in
  exists user levels base entries,
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    PendR m queue /\ aligned (preparedDecls user) queue entries /\
    map CachedPending.position entries = indices 0 (preparedDecls user) /\
    forall immediate p, install immediate (preparedDecls user) initial = inr p ->
      map key entries = map key (pendingChecks p) /\
      (entries = pendingChecks p <-> Forall (ViewAt immediate (preparedDecls user)) queue) /\
      (forall mode, Forall (ViewAt immediate (preparedDecls user)) queue ->
        AguaLPendingOrderedWalk.Remaining input m count last user levels base entries
          mode (environment p) ->
        checkDecls immediate mode (preparedDecls user) =
          inr (SourceIndex.environment (environment p))).
Proof.
  intros Small Hand Run. cbv zeta.
  destruct (selected_pool _ _ _ _ _ Small Hand Run)
    as (user & levels & base & entries & _ & Facts).
  exists user,levels,base,entries. exact Facts.
Qed.
End AguaLPendingOrderedSelection.
Print Assumptions AguaLPendingOrderedSelection.selected_pool AguaLPendingOrderedSelection.selected.
