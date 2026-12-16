(** Supply phase-A cursor safety and both arithmetic cases. Each
    aligned pending theorem gets its free-variable fact from parsing. *)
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
  AguaLPendingSliceWrites AguaLPendingSliceApply AguaLPendingSliceSingle
  AguaLELFChildSource Frontend SourcePreludeParse SourcePreparation
  ExportFastDriver CoreKnot SourceFastFrontend SourceConstructedPool
  SourceScheduledFrontend SourceDriverPhases SourceDriverFrontend SourceDriverReport
  SourceParallelPool CachedPending AguaLPendingSourceFailure AguaLPendingRowFailure
  AguaLPendingFoldSites AguaLPendingSliceBinary AguaLELFSourceReport
  AguaLELFReportCases AguaLPendingSliceClosed AguaLPendingSliceArithmetic
  AguaLPendingScratchPool AguaLPendingBoundCalls.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFGuardCases.
Local Opaque U W install queueOf pinned physicalLevelView
  CoreKnot.checkFuel SourcePreludeParse.declarations SourcePreparation.prepare
  ExportFastDriver.parseChunks.

Open Scope Z_scope.
Definition Cases input pins :=
  exists m count last user levels base entries,
    AguaLPendingPinResources.Resources base /\
    AguaLPendingScratchPool.Ready m /\
    Handoff input pins m count /\ PendingRun m count last /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode reserved,
      let imm := SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved in
      (exists error,
        AguaLPendingRowFailure.Conflict user levels base imm error /\
        AguaLELFReportCases.Errors input user mode reserved error) \/
      (exists p, install imm (preparedDecls user) initial = inr p /\
        AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
        entries = pendingChecks p /\
        (AguaLPendingFoldSites.Sites levels base (List.length (preparedDecls user)) ->
         AguaLPendingBoundCalls.Calls input m count last user levels base
           (pendingChecks p) mode (environment p) ->
         AguaLELFSourceReport.Reports input user mode reserved (SourceIndex.environment (environment p)))).

Theorem reduce input pins :
  AguaLELFReportCases.Cases input pins -> Cases input pins.
Proof.
  intros (m & count & last & user & levels & base & entries &
          Pool & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact (AguaLPendingSliceClosed.ready _ _ _ _ Hand)|].
  split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode reserved.
  destruct (All mode reserved) as [Fail|(p & Install & Ranks & Queue & Drive)].
  - left. exact Fail.
  - right. exists p. split; [exact Install|]. split; [exact Ranks|]. split; [exact Queue|].
    intros Fold Calls.
    exact (Drive Fold (fun _ => conj (AguaLPendingSliceClosed.writers input pins)
      (AguaLPendingSliceArithmetic.arithmetic input pins))
      (AguaLPendingBoundCalls.calls _ _ _ _ _ _ _ _ _ _ Calls)).
Qed.
End AguaLELFGuardCases.
Print Assumptions AguaLELFGuardCases.reduce.
