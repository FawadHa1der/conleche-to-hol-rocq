(** An actual record reply in the initialized caller-controlled execution
    contains the executed worker's packet. Its meaning is preserved in
    the promise view reached by subsequent execution of the same machine. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace
 SourcePromiseFineGlobalInvariant SourcePromiseFineGlobalExecution SourcePromiseFineHistory
 SourcePromiseFineHistoryLater SourceInstallComputedArray SourceInstallPublicationControl
 SourceInstallRecordState SourceTypedRefProtocol SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseCallerReply.
Module K:=SourcePromiseCallerScheduler.
Module C:=SourcePromiseClaimedScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module G:=SourcePromiseFineGlobalExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact received final key cell owner packet:
 0<parts->K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)received->
 K.Runs mode fuel pins ds hash parts base gate jobs received final->
 nth_error(S.records(K.shared received))key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=
  SourceTypedRefProtocol.Returned(inl(SourceInstallRecordState.Done B.Packet packet))->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(B.promises(S.body(K.shared final)))key.
Proof.
 intros Parts Prefix Suffix At Reply.
 destruct(K.actual mode fuel pins ds hash parts base gate jobs _ _ Prefix)as[prefix Before].
 pose proof(proj1(C.history mode fuel pins ds hash parts base gate jobs _ _ _ Before))as SharedBefore.
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs prefix(K.shared received)SharedBefore)
 as[history[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts(length ds)_ _ _ Global
  (SourcePromiseFineGlobalInvariant.initial mode fuel pins ds hash parts(length ds)))as Valid.
 destruct Valid as[Promises[Workers[events History]]].
 destruct(K.actual mode fuel pins ds hash parts base gate jobs _ _ Suffix)as[suffix After].
 pose proof(proj1(C.history mode fuel pins ds hash parts base gate jobs _ _ _ After))as SharedAfter.
 destruct(SourcePromiseFineSchedulerTrace.projected mode fuel pins ds hash parts base gate jobs _ _ _ SharedAfter)
 as[later[GlobalAfter LaterMembers]].
 pose proof(SourcePromiseFineGlobalTrace.progress mode fuel pins ds hash parts _ _ _ GlobalAfter)as Progress.
 pose proof(SourcePromiseFineHistoryLater.history mode fuel pins ds hash parts _ _ _ _ _ History Progress)as FinalHistory.
 eapply SourceInstallComputedArray.replied.
 - eapply SourcePromiseFineHistory.history;[exact Parts|exact FinalHistory].
 - exact At.
 - exact Reply.
Qed.
End Program.
End SourcePromiseCallerReply.
