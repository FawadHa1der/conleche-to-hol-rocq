(** Remove the stale-stamp premise from every visited worker, including
    the first. Restrict the outstanding width proof to check_block on an
    unpinned inductive declaration after the shape checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax CachedInstallDriver SourceIndex SourceRecordInstall
  X64Words X64 X64CallerExecution X64OutputBytes AguaL AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLELFWorkerSelection AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingReady AguaLPendingDriver AguaLPendingVisits AguaLPendingReadbackGrowth
  AguaLPendingPhaseB AguaLPendingRichQueue
  AguaLPendingPhysicalZero AguaLPendingLevelMemo AguaLPendingLqCore
  AguaLIwReset CachedState AguaLPendingWidths AguaLPendingRankHandoff
  AguaLPendingIndWidth AguaLPendingRankReads AguaLPendingInstallROM
  AguaLPendingStampVisit.
Import X64Words X64 X64CallerExecution X64OutputBytes AguaLFrontAllFileFast
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPreparedSourceRows
  AguaLELFSourceOutput AguaLPendingDecode AguaLPendingLoaded AguaLPendingDriver
  AguaLPendingPhaseB AguaLPendingRichQueue AguaLPendingLevelMemo
  AguaL AguaLIwReset AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady
  CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFWorkerStamps.

Local Opaque U W preparedDecls install queueOf SourceRecordInstall.immediate pinned physicalLevelView.

Definition Remaining input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    let initial := iwResetMemory (heap s) in
    exists later, exists Q : mem -> CachedState.CState -> Prop,
      Extends levels base later (heap s) /\
      Q initial CachedState.empty /\
      AguaLPendingLqCore.Calls Q mode fe entry k v g (vg pc) levels base initial.

Lemma workers input pins m count last user levels base entries mode fe :
  Handoff input pins m count -> Remaining input m count last user levels base entries mode fe ->
  AguaLPendingLqCore.Obligations input m count last user levels base entries mode fe.
Proof.
  intros Hand Sim j pc entry v g k s t Inside A B Position Ready Rows Event.
  destruct (Sim _ _ _ _ _ _ _ _ Inside A B Position Ready Rows Event)
    as (later & Q & Growth & Run).
  exists later,Q. split; [exact Growth|]. split; [|exact Run].
  exact (AguaLPendingStampVisit.visit _ _ _ _ _ _ _ _ _ _ _ _ Hand Inside Event).
Qed.

Open Scope Z_scope.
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
      AguaLPendingIndWidth.Blocks base (preparedDecls user) ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (Remaining input m count last user levels base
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
  pose proof (AguaLPendingInstallROM.prepared _ _ _ _ _ _ _ Hand Ready) as ROM.
  pose proof (AguaLPendingIndWidth.inductives _ _ _ _ _ _ _ ROM Install Blocks) as Sizes.
  pose proof (AguaLPendingWidths.widths _ _ ROM Sizes) as Widths.
  destruct (AguaLPendingRankHandoff.records _ _ _ _ _ _ _ _ _ _ _ _
    Ready Widths Related Aligned Install) as [Reads Same].
  split; [exact Reads|]. split; [exact Same|]. intro Rules.
  rewrite <- Same in Rules.
  pose proof (Worker mode (environment p)
    (AguaLPendingLqCore.remaining _ _ _ _ _ _ _ _ _ _ Zero
      (workers _ _ _ _ _ _ _ _ _ _ _ Hand Rules))) as Walk.
  unfold checkDecls. rewrite Install, <- Same, Walk. reflexivity.
Qed.

End AguaLELFWorkerStamps.
Print Assumptions AguaLELFWorkerStamps.workers AguaLELFWorkerStamps.accepted.
