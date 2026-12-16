(** For each source mode either expose the exact first failing row and
    driver report, or keep the queue and worker obligations at the actual
    installed environment. The statement does not assume installation. *)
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
  AguaLPendingFoldSites AguaLPendingSliceBinary AguaLELFSourceReport.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFReportCases.
Local Opaque U W install queueOf pinned physicalLevelView
  CoreKnot.checkFuel SourcePreludeParse.declarations SourcePreparation.prepare
  ExportFastDriver.parseChunks.

Definition Errors input user mode reserved error :=
  forall chunks, Frontend.concatBytes chunks = octets input ->
    SourceFastFrontend.run mode reserved chunks = inl (SourceFastFrontend.CheckFailure error) /\
    forall missing hash jobs,
      SourceDriverReport.run mode reserved chunks missing hash jobs =
        Some (SourceDriverReport.Checked (List.length (Frontend.st_decls user))
          (inl (SourceParallelPool.CheckFailure error))) /\
      SourceDriverFrontend.run mode reserved chunks missing hash jobs =
         Some (inl (SourceScheduledFrontend.ParallelFailure (SourceParallelPool.CheckFailure error))).

Theorem reports input user mode reserved error :
  Parsed input user ->
  checkDecls (SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved)
    mode (preparedDecls user) = inl error ->
  Errors input user mode reserved error.
Proof.
  intros Parse Good chunks Bytes.
  pose proof (proj2 (proj2 Parse) chunks Bytes) as Read.
  assert (All : forall missing hash jobs,
     SourceDriverReport.run mode reserved chunks missing hash jobs =
       Some (SourceDriverReport.Checked (List.length (Frontend.st_decls user))
          (inl (SourceParallelPool.CheckFailure error)))).
  { intros missing hash jobs.
    unfold SourceDriverReport.run. rewrite Read. cbn [SourceFastFrontend.declarationsOf].
    rewrite SourceDriverPhases.exact. unfold preparedDecls in Good. rewrite Good. reflexivity. }
  assert (Front : forall missing hash jobs,
     SourceDriverFrontend.run mode reserved chunks missing hash jobs =
         Some (inl (SourceScheduledFrontend.ParallelFailure (SourceParallelPool.CheckFailure error)))).
  { intros missing hash jobs. rewrite <- SourceDriverReport.erasure, All. reflexivity. }
  split.
  - unfold SourceFastFrontend.run. rewrite SourceFastFrontend.builtin_parsed.
    cbn [SourceFastFrontend.preludeResult]. unfold SourceFastFrontend.parseResult.
    rewrite Read. change (SourceFastFrontend.checkResult
      (checkDecls (SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved)
        mode (preparedDecls user)) = inl (SourceFastFrontend.CheckFailure error)).
    rewrite Good. reflexivity.
  - intros missing hash jobs. exact (conj (All missing hash jobs) (Front missing hash jobs)).
Qed.

Open Scope Z_scope.
Definition Cases input pins :=
  exists m count last user levels base entries,
    AguaLPendingPinResources.Resources base /\
    Handoff input pins m count /\ PendingRun m count last /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode reserved,
      let imm := SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved in
      (exists error,
        AguaLPendingRowFailure.Conflict user levels base imm error /\
        Errors input user mode reserved error) \/
      (exists p, install imm (preparedDecls user) initial = inr p /\
        AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
        entries = pendingChecks p /\
        (AguaLPendingFoldSites.Sites levels base (List.length (preparedDecls user)) ->
         ((1 < Z.to_nat (U count))%nat -> AguaLPendingSliceBinary.Remaining input pins /\
           AguaLPendingSliceResidue.Arithmetic input pins) ->
         AguaLPendingGraphWalk.Calls input m count last user levels base
           (pendingChecks p) mode (environment p) ->
         AguaLELFSourceReport.Reports input user mode reserved (SourceIndex.environment (environment p)))).

Theorem cases input pins :
  AguaLELFChildSource.Agreement input pins -> Cases input pins.
Proof.
  intros (m & count & last & user & levels & base & entries &
          Pool & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode reserved imm.
  destruct (install imm (preparedDecls user) initial) as [error|p] eqn:Install.
  - left. exists error. split.
    + exact (proj1 (AguaLPendingRowFailure.conflict _ _ _ _ _ _ imm error Ready) Install).
    + apply reports; [exact ParsedAt|]. unfold checkDecls.
      unfold imm in Install. rewrite Install. reflexivity.
  - right. exists p. split; [reflexivity|].
    destruct (All mode CoreKnot.checkFuel reserved p Install) as (Ranks & Queue & Derive).
    split; [exact Ranks|]. split; [exact Queue|]. intros Sites Prior Calls.
    apply (AguaLELFSourceReport.reports _ _ _ _ _ ParsedAt). apply Derive.
    + exact (AguaLPendingFoldSites.prepared _ _ _ _ _ _ _ Ready Sites).
    + intro Many. destruct (Prior Many) as [Rule Math].
      exact (conj (AguaLPendingSliceBinary.room input pins Rule) Math).
    + exact Calls.
Qed.
End AguaLELFReportCases.
Print Assumptions AguaLELFReportCases.reports AguaLELFReportCases.cases.
