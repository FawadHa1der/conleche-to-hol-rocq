(** The ready packet is derived from the worker instructions executed
    in the same initialized caller history. Its meaning is retained
    through a later actual shared execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace
 SourcePromiseFineGlobalInvariant SourcePromiseFineGlobalExecution SourcePromiseFineHistory
 SourcePromiseFineHistoryLater SourcePromiseFinePhase SourcePromiseWorkerPacket SourceInstallComputedArray SourceInstallPublicationControl
 SourceInstallRecordState SourceTypedRefProtocol SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseCallerReady.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact received final key owner packet:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)received->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs received final->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared received)owner=SourcePromiseFinePhase.Ready key packet->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Prefix Suffix Ready.
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Prefix)as[prefix Before].
 pose proof(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ Before))as SharedBefore.
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs prefix(SourcePromiseCallerScheduler.shared received)SharedBefore)
 as[history[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts(length ds)_ _ _ Global
  (SourcePromiseFineGlobalInvariant.initial mode fuel pins ds hash parts(length ds)))as Valid.
 destruct Valid as[Promises[Workers[events History]]].
 pose proof(Workers owner)as Executed.
 change(SourcePromiseFineInvariant.SourcePromiseFineInvariant.Valid mode fuel pins ds hash parts
  (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared received)))owner
  (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared received)owner))in Executed.
 rewrite Ready in Executed.
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Suffix)as[suffix After].
 pose proof(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ After))as SharedAfter.
 destruct(SourcePromiseFineSchedulerTrace.projected mode fuel pins ds hash parts base gate jobs _ _ _ SharedAfter)
 as[later[GlobalAfter LaterMembers]].
 pose proof(SourcePromiseFineGlobalTrace.progress mode fuel pins ds hash parts _ _ _ GlobalAfter)as Progress.
 eapply SourcePromiseFineHistory.computed;[exact Parts|].
 destruct Executed as(start & checked & Worker & Earlier).
 exists start,checked;split;[exact Worker|eapply SourcePromiseWorkerPacket.append;[exact Earlier|exact Progress]].
Qed.
End Program.
End SourcePromiseCallerReady.
