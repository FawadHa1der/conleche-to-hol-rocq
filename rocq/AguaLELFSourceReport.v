(** Interpret declaration success at the source driver's fuel. The
    record count precedes prelude insertion and hoisting. Quantifying
    over jobs here concerns the source scheduler alone. *)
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
  SourceScheduledFrontend SourceDriverPhases SourceDriverFrontend SourceDriverReport.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFSourceReport.
Local Opaque U W install queueOf pinned physicalLevelView
  CoreKnot.checkFuel SourcePreludeParse.declarations SourcePreparation.prepare
  ExportFastDriver.parseChunks checkDecls.

Definition Reports input user mode reserved env :=
  forall chunks, Frontend.concatBytes chunks = octets input ->
    SourceFastFrontend.run mode reserved chunks = inr env /\
    forall missing hash jobs,
      SourceDriverReport.run mode reserved chunks missing hash jobs =
        Some (SourceDriverReport.Checked (List.length (Frontend.st_decls user)) (inr env)) /\
      SourceDriverFrontend.run mode reserved chunks missing hash jobs = Some (inr env).

Theorem reports input user mode reserved env :
  Parsed input user ->
  checkDecls (SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved)
    mode (preparedDecls user) = inr env ->
  Reports input user mode reserved env.
Proof.
  intros Parse Good chunks Bytes.
  pose proof (proj2 (proj2 Parse) chunks Bytes) as Read.
  assert (All : forall missing hash jobs,
     SourceDriverReport.run mode reserved chunks missing hash jobs =
       Some (SourceDriverReport.Checked (List.length (Frontend.st_decls user)) (inr env))).
  { intros missing hash jobs.
    unfold SourceDriverReport.run. rewrite Read. cbn [SourceFastFrontend.declarationsOf].
    rewrite SourceDriverPhases.exact. unfold preparedDecls in Good. rewrite Good. reflexivity. }
  assert (Front : forall missing hash jobs,
     SourceDriverFrontend.run mode reserved chunks missing hash jobs = Some (inr env)).
  { intros missing hash jobs. rewrite <- SourceDriverReport.erasure, All. reflexivity. }
  split.
  - unfold SourceFastFrontend.run. rewrite SourceFastFrontend.builtin_parsed.
    cbn [SourceFastFrontend.preludeResult]. unfold SourceFastFrontend.parseResult.
    rewrite Read. change (SourceFastFrontend.checkResult
      (checkDecls (SourceRecordInstall.immediate mode CoreKnot.checkFuel reserved)
        mode (preparedDecls user)) = inr env).
    rewrite Good. reflexivity.
  - intros missing hash jobs. exact (conj (All missing hash jobs) (Front missing hash jobs)).
Qed.

Open Scope Z_scope.
Definition ReportAgreement input pins :=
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
      (AguaLPendingChildSites.Sites levels base (List.length (preparedDecls user)) ->
       ((1 < Z.to_nat (U count))%nat -> AguaLPendingSliceSingle.Remaining input pins /\
         AguaLPendingSliceResidue.Arithmetic input pins) ->
       AguaLPendingGraphWalk.Calls input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       Reports input user mode reserved (SourceIndex.environment (environment p))).
Theorem reduce input pins :
  AguaLELFChildSource.Agreement input pins -> ReportAgreement input pins.
Proof.
  intros (m & count & last & user & levels & base & entries &
          Pool & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode reserved p Install.
  destruct (All mode CoreKnot.checkFuel reserved p Install) as (Ranks & Queue & Derive).
  split; [exact Ranks|]. split; [exact Queue|]. intros Sites Prior Calls.
  apply (reports _ _ _ _ _ ParsedAt). apply Derive; [exact Sites| |exact Calls].
  intro Many. destruct (Prior Many) as [Rule Math].
  exact (conj (AguaLPendingSliceSingle.room input pins Rule) Math).
Qed.
End AguaLELFSourceReport.
Print Assumptions AguaLELFSourceReport.reports AguaLELFSourceReport.reduce.
