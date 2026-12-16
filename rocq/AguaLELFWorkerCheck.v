(** Reduce the ELF acceptance branch to concrete obligations on the
    recovered worker inputs and the source installation. The zero pin,
    visibility words and queue identity all refer to one prepared heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax CachedInstallDriver SourceIndex SourceRecordInstall
  X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLELFWorkerSelection AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingReady AguaLPendingDriver AguaLPendingPhaseB AguaLPendingRichQueue
  AguaLPendingPhysicalZero AguaLPendingLevelMemo AguaLPendingLqWorker
  AguaLPendingWidths AguaLPendingRankHandoff AguaLPendingRankReads.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo CachedInstallDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFWorkerCheck.

Local Opaque U W preparedDecls install queueOf SourceRecordInstall.immediate pinned physicalLevelView.

Theorem accepted input pins final out l :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLELFWorkerSelection.Report input pins final out l -> AcceptRequest out ->
  exists m count last user levels base entries,
    Handoff input pins m count /\ PendingRun m count last /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode fuel reserved p,
      install (SourceRecordInstall.immediate mode fuel reserved)
        (preparedDecls user) initial = inr p ->
      AguaLPendingWidths.Inductives base (preparedDecls user) ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingLqWorker.Obligations input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p))).
Proof.
  intros Small [_ [Forward _]] Accept.
  destruct (Forward Accept) as (_ & m & count & last & Hand & Run & Related & _).
  destruct (AguaLPendingPhysicalZero.reduce _ _ _ _ _ Small Hand Run)
    as (user & levels & base & entries & ParsedAt & Ready & Zero & Aligned & Worker).
  exists m,count,last,user,levels,base,entries.
  split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode fuel reserved p Install Blocks.
  pose proof (AguaLPendingWidths.prepared _ _ _ _ _ _ _ Hand Ready Blocks) as Widths.
  destruct (AguaLPendingRankHandoff.records _ _ _ _ _ _ _ _ _ _ _ _
    Ready Widths Related Aligned Install) as [Reads Same].
  split; [exact Reads|]. split; [exact Same|]. intro Remaining.
  rewrite <- Same in Remaining.
  pose proof (Worker mode (environment p)
    (AguaLPendingLqWorker.remaining _ _ _ _ _ _ _ _ _ _ Zero Remaining)) as Walk.
  unfold checkDecls. rewrite Install, <- Same, Walk. reflexivity.
Qed.

End AguaLELFWorkerCheck.
Print Assumptions AguaLELFWorkerCheck.accepted.
