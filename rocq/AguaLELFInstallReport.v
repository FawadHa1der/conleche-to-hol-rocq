(** Eliminate the child-handle premise at the same prepared heap.
    Each repeated copy has its own checked guard. The source
    conclusion uses the real user parse and source scheduler. *)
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
  AguaLELFSourceReport AguaLPendingPinComplete AguaLPendingSliceCopies.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFInstallReport.
Local Opaque U W install queueOf pinned physicalLevelView
  CoreKnot.checkFuel SourcePreludeParse.declarations SourcePreparation.prepare
  ExportFastDriver.parseChunks checkDecls.

Local Opaque preparedDecls SourceRecordInstall.immediate.
Open Scope Z_scope.

Lemma single input pins :
  AguaLPendingSliceCopies.Remaining input pins -> AguaLPendingSliceSingle.Remaining input pins.
Proof.
  intros Other owner k b d s x y Allowed Several Path Base Count.
  destruct (AguaLPendingSliceCopies.copies owner) eqn:Pick.
  - exact (AguaLPendingSliceCopies.reached _ _ _ _ _ _ Path Pick b d x y eq_refl Base Count).
  - exact (Other _ _ _ _ _ _ _ Allowed Several Pick Path Base Count).
Qed.

Definition Agreement input pins :=
  exists m count last user levels base entries,
    AguaLPendingPinResources.Resources base /\
    Handoff input pins m count /\ PendingRun m count last /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode reserved p,
      install (SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved)
        (preparedDecls user) initial = inr p ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingPinComplete.Sites levels base (List.length (preparedDecls user)) ->
       ((1 < Z.to_nat (U count))%nat -> AguaLPendingSliceCopies.Remaining input pins /\
         AguaLPendingSliceResidue.Arithmetic input pins) ->
       AguaLPendingGraphWalk.Calls input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       AguaLELFSourceReport.Reports input user mode reserved (SourceIndex.environment (environment p))).
Theorem reduce input pins :
  AguaLELFSourceReport.ReportAgreement input pins -> Agreement input pins.
Proof.
  intros (m & count & last & user & levels & base & entries &
          Pool & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode reserved p Install.
  destruct (All mode reserved p Install) as (Ranks & Queue & Derive).
  split; [exact Ranks|]. split; [exact Queue|]. intros Fold Prior Calls.
  apply Derive.
  - exact (AguaLPendingPinComplete.children _ _ _
      (AguaLPendingPinComplete.ready _ _ _ _ _ _ Ready) Fold).
  - intro Many. destruct (Prior Many) as [Other Math].
    exact (conj (single input pins Other) Math).
  - exact Calls.
Qed.

Theorem loaded input pins :
  AguaLELFLoadedSource.Agreement input pins -> Agreement input pins.
Proof.
  intro A. exact (reduce _ _ (AguaLELFSourceReport.reduce _ _ (AguaLELFChildSource.reduce _ _ A))).
Qed.
End AguaLELFInstallReport.
Print Assumptions AguaLELFInstallReport.single AguaLELFInstallReport.reduce
  AguaLELFInstallReport.loaded.
