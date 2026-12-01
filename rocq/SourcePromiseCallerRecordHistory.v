(** Actual initialized caller execution supplies the complete physical record history, independently of packet semantics or a positive partition bound. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace SourcePromiseFineGlobalInvariant
 SourcePromiseFineHistory
 SourceInstallPublicationArray SourceInstallPublicationControl SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseCallerRecordHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma raw_call final key cell event out:SourcePromiseFineHistory.Call mode fuel pins ds hash parts final key cell event out->SourceInstallPublicationControl.Step SourceParallelInstallBody.Packet cell event out.
Proof.
 intro Run;destruct Run.
 - eapply SourceInstallPublicationControl.read;exact H.
 - eapply SourceInstallPublicationControl.claim;exact H.
 - eapply SourceInstallPublicationControl.write;exact H0.
 - eapply SourceInstallPublicationControl.tick;exact H.
Qed.
Lemma raw_history final refs events out:SourcePromiseFineHistory.Runs mode fuel pins ds hash parts final refs events out->SourceInstallPublicationArray.Runs SourceParallelInstallBody.Packet refs events out.
Proof.
 intro Run;induction Run as[refs|refs event middle events out First Rest IH].
 - constructor.
 - eapply SourceInstallPublicationArray.more;[|exact IH].
   destruct First as[refs key before event after At Call];eapply SourceInstallPublicationArray.indexed;[exact At|eapply raw_call;exact Call].
Qed.
Theorem record_history out:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)out->
 exists events,SourceInstallPublicationArray.Runs SourceParallelInstallBody.Packet(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet(length ds))events(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out)).
Proof.
 intro Run;destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Run)as[visits Claimed].
 pose proof(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ Claimed))as Shared.
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs visits(SourcePromiseCallerScheduler.shared out)Shared)
 as[history[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts(length ds)_ _ _ Global
  (SourcePromiseFineGlobalInvariant.initial mode fuel pins ds hash parts(length ds)))as Valid.
 destruct Valid as[Promises[Workers[events History]]];exists events;eapply raw_history;exact History.
Qed.
End Program.
End SourcePromiseCallerRecordHistory.
