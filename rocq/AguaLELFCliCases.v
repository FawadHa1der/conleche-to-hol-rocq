(** Explain the entire source CLI result for this file on the machine
    success path. The error witnesses are disagreements to exclude. *)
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
  AguaLPendingScratchPool AguaLPendingBoundCalls AguaLELFGuardCases AguaLELFSourceCli
  AguaLPendingFailedVisit.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFCliCases.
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
    forall reserved,
      let imm := SourceRecordInstall.immediate ModeVerified CoreKnot.checkFuel reserved in
      (exists error, AguaLPendingRowFailure.Conflict user levels base imm error /\
        AguaLELFSourceCli.Rejected input user reserved error) \/
      (exists p, install imm (preparedDecls user) initial = inr p /\
        AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
        entries = pendingChecks p /\
        ((exists error,
           AguaLPendingFailedVisit.Failed input pins m count last user levels base
             entries ModeVerified (environment p) error /\
           AguaLELFSourceCli.Rejected input user reserved error /\
           (AguaLPendingFoldSites.Sites levels base (List.length (preparedDecls user)) ->
            ~ AguaLPendingBoundCalls.Calls input m count last user levels base entries
              ModeVerified (environment p))) \/
         AguaLELFSourceCli.Accepted input user reserved
           (SourceIndex.environment (environment p)))).

Theorem classify input pins :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLELFGuardCases.Cases input pins -> Cases input pins.
Proof.
  intros Small (m & count & last & user & levels & base & entries &
          Pool & Space & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact Space|]. split; [exact Hand|]. split; [exact Run|].
  split; [exact ParsedAt|]. split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros reserved imm.
  destruct (All ModeVerified reserved)
    as [(error & Conflict & Reason)|(p & Install & Ranks & Queue & Verify)].
  - left. exists error. exact (conj Conflict (AguaLELFSourceCli.rejected _ _ _ _ Reason)).
  - right. exists p. split; [exact Install|]. split; [exact Ranks|]. split; [exact Queue|].
    destruct (CachedPending.walk ModeVerified (environment p) entries) as [error|u] eqn:Result.
    + left. exists error. split.
      * exact (AguaLPendingFailedVisit.locate _ _ _ _ _ _ _ _ _ _ _ _
          Small Hand Run Ready Zero Aligned Result).
      * assert (Bad : AguaLELFSourceCli.Rejected input user reserved error).
        { apply AguaLELFSourceCli.rejected. apply AguaLELFReportCases.reports; [exact ParsedAt|].
          unfold checkDecls. rewrite Install, <- Queue, Result. reflexivity. }
        split; [exact Bad|]. intros Fold Calls. rewrite Queue in Calls.
        exact (AguaLELFSourceCli.exclusive _ _ _ _ _
          (AguaLELFSourceCli.accepted _ _ _ _ (Verify Fold Calls)) Bad).
    + right. apply AguaLELFSourceCli.accepted.
      apply AguaLELFSourceReport.reports; [exact ParsedAt|].
      unfold checkDecls. rewrite Install, <- Queue, Result. reflexivity.
Qed.
End AguaLELFCliCases.
Print Assumptions AguaLELFCliCases.classify.
