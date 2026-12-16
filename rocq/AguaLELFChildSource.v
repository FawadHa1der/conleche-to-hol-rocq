(** The reduced obligations on the actual heap name the derived
    level children, CTL cursor writes and two arithmetic returns.
    No change to the loaded execution or the source conclusion. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax CachedInstallDriver SourceIndex SourceRecordInstall
  X64Words X64 X64CallerExecution X64OutputBytes AguaL AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLELFWorkerSelection AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingReady AguaLPendingDriver AguaLPendingSourceRank AguaLPendingChoice
  AguaLPendingPhaseB AguaLPendingRichQueue
  AguaLPendingLevelMemo AguaLPendingOrderedSelection AguaLPendingOrderedWalk
  AguaLPendingWidths AguaLPendingRankHandoff
  AguaLPendingIndWidth AguaLPendingRankReads AguaLPendingInstallROM
  AguaLPendingBlockFinal AguaLELFOrderedCheck AguaLPendingIwLayout
  AguaLPendingPinResources AguaLPendingGraphInstall AguaLPendingGraphWalk
  AguaLPendingWorkerLoaded AguaLPendingWorkerPrefix AguaLPendingGraphState
  AguaLPendingGraphTargets AguaLPendingSliceOwners AguaLELFLoadedSource
  AguaLPendingPinSites AguaLPendingSliceCursor AguaLPendingSliceDirect AguaLPendingChildSites AguaLPendingSliceResidue
  AguaLPendingSliceWrites AguaLPendingSliceApply.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFChildSource.

Local Opaque U W preparedDecls install queueOf SourceRecordInstall.immediate pinned physicalLevelView.

Open Scope Z_scope.
Definition Agreement input pins :=
  exists m count last user levels base entries,
    AguaLPendingPinResources.Resources base /\
    Handoff input pins m count /\ PendingRun m count last /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode fuel reserved p,
      install (SourceRecordInstall.immediate mode fuel reserved)
        (preparedDecls user) initial = inr p ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingChildSites.Sites levels base (List.length (preparedDecls user)) ->
       ((1 < Z.to_nat (U count))%nat -> AguaLPendingSliceWrites.Room input pins /\
         AguaLPendingSliceResidue.Arithmetic input pins) ->
       AguaLPendingGraphWalk.Calls input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p))).
Theorem reduce input pins :
  AguaLELFLoadedSource.Agreement input pins -> Agreement input pins.
Proof.
  intro Original. destruct Original
    as (m & count & last & user & levels & base & entries &
        Pool & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode fuel reserved p Install.
  destruct (All mode fuel reserved p Install) as (Ranks & Queue & Derive).
  split; [exact Ranks|]. split; [exact Queue|]. intros Sites Prior Calls.
  apply Derive.
  - exact (AguaLPendingPinSites.sufficient _ _ _
      (AguaLPendingChildSites.sufficient _ _ _ Sites)).
  - intro Many. destruct (Prior Many) as [Space Math].
    exact (AguaLPendingSliceApply.remaining input pins m
      (AguaLPendingSliceWrites.targets input pins Space)
      (AguaLPendingSliceResidue.remaining input pins Math m)).
  - exact Calls.
Qed.

Theorem completed input pins :
  Z.of_nat (List.length input) < halfModulus ->
  CompletedPending input pins -> Agreement input pins.
Proof.
  intros Size Done. exact (reduce _ _ (AguaLELFLoadedSource.completed _ _ Size Done)).
Qed.
End AguaLELFChildSource.
