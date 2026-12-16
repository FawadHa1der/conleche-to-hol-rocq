(** The prepared state, ROM and installed records use the same witness
    as the successful worker calls. Visibility needs the remaining widths.
    Logical acceptance also needs installation success and worker simulation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceIndex SourceRecordInstall CachedInstallDriver
  X64Words AguaL AguaCheckerPinStage AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingReady AguaLPendingRichQueue AguaLPendingGuardIntegration
  AguaLPendingWorkerSelection AguaLPendingInstallROM AguaLPendingRankReads
  AguaLPendingRankFold AguaLPendingRankHandoff.
Import X64Words AguaL AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorkerSelection CachedInstallDriver.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPendingInstalledCheck.

Local Opaque preparedDecls U W install queueOf checkerPinROM SourceRecordInstall.immediate.

Definition InstalledQueue input pins m count last :=
  let queue := queueOf m (Z.to_nat (U count)) in
  Handoff input pins m count /\ PendingRun m count last /\ PendR m queue /\
  exists user levels base entries,
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    (exists rest, bytes base 244 = checkerPinROM ++ rest) /\
    aligned (preparedDecls user) queue entries /\
    (AguaLPendingRankFold.Widths base (preparedDecls user) ->
      forall mode fuel reserved p,
      install (SourceRecordInstall.immediate mode fuel reserved)
        (preparedDecls user) initial = inr p ->
      AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\
      entries = pendingChecks p /\
      (AguaLPendingGuardIntegration.Remaining input m count last user levels base
         (pendingChecks p) mode (environment p) ->
       checkDecls (SourceRecordInstall.immediate mode fuel reserved) mode
         (preparedDecls user) = inr (SourceIndex.environment (environment p)))).

Theorem installed input pins m count last :
  Selection input pins m count last -> InstalledQueue input pins m count last.
Proof.
  intros (Hand & Run & Related & user & levels & base & entries &
    Parse & Ready & Aligned & _ & Verified).
  unfold InstalledQueue. cbv zeta.
  split; [exact Hand|]. split; [exact Run|]. split; [exact Related|].
  exists user,levels,base,entries.
  split; [exact Parse|]. split; [exact Ready|].
  split; [exact (AguaLPendingInstallROM.prepared _ _ _ _ _ _ _ Hand Ready)|].
  split; [exact Aligned|]. intros Widths mode fuel reserved p Install.
  destruct (AguaLPendingRankHandoff.records _ _ _ _ _ _ _ _ _ _ _ _
    Ready Widths Related Aligned Install) as [Views Same].
  destruct (Verified _ _ Install) as (_ & Equal & Complete).
  split; [exact Views|]. split; [exact Same|].
  intro Sim. apply (Complete mode (proj1 Equal Same)). rewrite Same. exact Sim.
Qed.

End AguaLPendingInstalledCheck.
Print Assumptions AguaLPendingInstalledCheck.installed.
