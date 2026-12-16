(** At the print request, specialize the source comparison to the
    observed sequence of calls and operands at each pending visit. The
    inductive premise compares workspace fields, independently of the
    returned installation accumulator. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import AguaLPendingPinResources Syntax CachedInstallDriver SourceIndex SourceRecordInstall
  X64Words X64 X64CallerExecution X64OutputBytes AguaL AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLELFWorkerSelection AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingReady AguaLPendingDriver AguaLPendingSourceRank AguaLPendingChoice
  AguaLPendingPhaseB AguaLPendingRichQueue
  AguaLPendingLevelMemo AguaLPendingOrderedSelection AguaLPendingOrderedWalk
  AguaLPendingWidths AguaLPendingRankHandoff
  AguaLPendingIndWidth AguaLPendingRankReads AguaLPendingInstallROM
  AguaLPendingBlockFinal.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaLPendingChoice AguaLPendingSourceRank
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFOrderedCheck.

Local Opaque U W preparedDecls install queueOf SourceRecordInstall.immediate pinned physicalLevelView.

Definition Layouts base ds :=
  forall i block np v, nth_error ds i = Some (DeclInd block np) ->
    ContextAt base i (DeclInd block np) -> U v = Z.of_nat (rank ds i) ->
    AguaLPendingBlockFinal.Workspace base i block np v.

Lemma blocks base ds : Layouts base ds -> AguaLPendingIndWidth.Blocks base ds.
Proof.
  intros All i block np v At Source Before.
  exact (AguaLPendingBlockFinal.general _ _ _ _ _ (All i block np v At Source Before)).
Qed.

Open Scope Z_scope.
Theorem ordered input pins :
  Z.of_nat (List.length input) < halfModulus ->
  CompletedPending input pins ->
  exists m count last user levels base entries,
    AguaLPendingPinResources.Resources base /\
    Handoff input pins m count /\ PendingRun m count last /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode fuel reserved p,
      install (SourceRecordInstall.immediate mode fuel reserved)
        (preparedDecls user) initial = inr p ->
      Layouts base (preparedDecls user) ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingOrderedWalk.Remaining input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p))).
Proof.
  intros Small (m & count & last & Hand & Run).
  destruct (AguaLPendingOrderedSelection.selected_pool _ _ _ _ _ Small Hand Run)
    as (user & levels & base & entries & PoolAt & ParsedAt & Ready & Zero & Related & Aligned & _ & All).
  exists m,count,last,user,levels,base,entries.
  split; [exact PoolAt|]. split; [exact Hand|]. split; [exact Run|]. split; [exact ParsedAt|].
  split; [exact Ready|]. split; [exact Zero|]. split; [exact Aligned|].
  intros mode fuel reserved p Install Blocks.
  pose proof (AguaLPendingInstallROM.prepared _ _ _ _ _ _ _ Hand Ready) as ROM.
  pose proof (AguaLPendingIndWidth.inductives _ _ _ _ _ _ _ ROM Install
    (blocks _ _ Blocks)) as Sizes.
  pose proof (AguaLPendingWidths.widths _ _ ROM Sizes) as Widths.
  destruct (AguaLPendingRankHandoff.records _ _ _ _ _ _ _ _ _ _ _ _
    Ready Widths Related Aligned Install) as [Reads Same].
  split; [exact Reads|]. split; [exact Same|]. intro Rules.
  rewrite <- Same in Rules.
  destruct (All _ _ Install) as (_ & Views & Complete).
  exact (Complete mode (proj1 Views Same) Rules).
Qed.

Theorem accepted_pool input pins final out l :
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
      Layouts base (preparedDecls user) ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingOrderedWalk.Remaining input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p))).
Proof.
  intros Small [_ [Forward _]] Accept.
  destruct (Forward Accept) as (_ & m & count & last & Hand & Run & _).
  exact (ordered input pins Small
    (ex_intro _ m (ex_intro _ count (ex_intro _ last (conj Hand Run))))).
Qed.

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
      Layouts base (preparedDecls user) ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingOrderedWalk.Remaining input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p))).
Proof.
  intros Small Report Accept.
  destruct (accepted_pool _ _ _ _ _ Small Report Accept)
    as (m & count & last & user & levels & base & entries & _ & Facts).
  exists m,count,last,user,levels,base,entries. exact Facts.
Qed.

End AguaLELFOrderedCheck.
Print Assumptions AguaLELFOrderedCheck.ordered AguaLELFOrderedCheck.accepted_pool AguaLELFOrderedCheck.blocks AguaLELFOrderedCheck.accepted.
