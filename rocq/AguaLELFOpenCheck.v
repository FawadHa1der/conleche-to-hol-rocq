(** Use the same prepared heap throughout graph installation, pending
    selection and the worker proof. The final implications name the
    remaining installation and worker correspondences explicitly. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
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
  AguaLPendingPersistentVisit.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFOpenCheck.

Local Opaque U W preparedDecls install queueOf SourceRecordInstall.immediate pinned physicalLevelView.

Open Scope Z_scope.
Theorem accepted input pins final out l :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLELFWorkerSelection.Report input pins final out l -> AcceptRequest out ->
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
      (AguaLPendingGraphInstall.Sites levels base (List.length (preparedDecls user)) ->
       (forall j, (0 < j < Z.to_nat (U count))%nat ->
          AguaLPendingPersistentVisit.Earlier m count j) ->
       AguaLPendingGraphWalk.Calls input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p))).
Proof.
  intros Small Report Accept.
  destruct (AguaLELFOrderedCheck.accepted_pool _ _ _ _ _ Small Report Accept)
    as (m & count & last & user & levels & base & entries &
        Pool & Hand & Run & ParsedAt & Ready & Zero & Aligned & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact Pool|]. split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode fuel reserved p Install.
  assert (LayoutsAt : AguaLELFOrderedCheck.Layouts base (preparedDecls user)).
  { intros i block np v _ _ _. exact (AguaLPendingIwLayout.workspace base i block np v). }
  destruct (All mode fuel reserved p Install LayoutsAt) as (Ranks & Same & Derive).
  split; [exact Ranks|]. split; [exact Same|]. intros Sites Prior Calls.
  apply Derive. apply AguaLPendingGraphWalk.remaining.
  - exact (AguaLPendingGraphInstall.installed _ _ _ _ _ _ Ready Pool Sites).
  - intros j Past Bound.
    exact (AguaLPendingPersistentVisit.previous _ _ _ (Prior j (conj Past Bound))).
  - exact Calls.
Qed.

End AguaLELFOpenCheck.
Print Assumptions AguaLELFOpenCheck.accepted.
