(** Every visited state of the common caller/live execution has the
    actual initialized record history in the same final promise view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelCallerProjection
 SourceParallelEffectMachine SourceParallelEffectProjection SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalExecution SourcePromiseFineGlobalTrace SourcePromiseFineHistory
 SourceParallelInstallBody SourceInstallComputedArray SourceInstallPublicationArray SourceInstallPublicationControl
 SourceInstallRecordState SourceTypedRefProtocol SourceInstallExpectedPacket.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCallerHistory.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition shared s:=SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s).
Definition promises s:=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(shared s)).
Definition records s:=SourcePromiseFineSchedulerExecution.records(shared s).
Theorem global stride programs visits after:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->exists projected,
 SourcePromiseFineGlobalExecution.Trace mode fuel pins ds hash parts(SourcePromiseFineGlobalExecution.initial(length ds))projected(SourcePromiseFineSchedulerExecution.project(shared after)) /\
 (forall endpoint,In endpoint visits->In(SourcePromiseFineSchedulerExecution.project(shared endpoint))projected).
Proof.
 intro Run.
 destruct(SourceParallelCallerProjection.history T mode fuel pins ds hash parts base gate jobs _ _ _ Run)as[effects[Effects EffectMembers]].
 destruct(SourceParallelEffectProjection.shared T mode fuel pins ds hash parts base gate jobs _ _ _ Effects)as[schedulers[Schedulers SchedulerMembers]].
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs schedulers(shared after)Schedulers)
 as[projected[Global GlobalMembers]].
 exists projected;split;[exact Global|intros endpoint Member].
 exact(GlobalMembers (shared endpoint)(SchedulerMembers (SourceParallelCallerMachine.effect T endpoint)(EffectMembers endpoint Member))).
Qed.
Theorem record_at stride programs visits after endpoint:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->In endpoint visits->
 exists events,SourcePromiseFineHistory.Runs mode fuel pins ds hash parts(promises after)(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet(length ds))events(records endpoint).
Proof.
 intros Run Member;destruct(global stride programs visits after Run)as[projected[Global Members]].
 destruct(SourcePromiseFineGlobalTrace.record_at mode fuel pins ds hash parts(length ds)projected(SourcePromiseFineSchedulerExecution.project(shared after))(SourcePromiseFineSchedulerExecution.project(shared endpoint))Global(Members endpoint Member))as[events[History Later]].
 exists events;exact History.
Qed.
Theorem replied stride programs visits after endpoint key cell owner packet:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->In endpoint visits->
 nth_error(records endpoint)key=Some cell->SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inl(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(promises after)key.
Proof.
 intros Parts Run Member At Reply;destruct(record_at stride programs visits after endpoint Run Member)as[events History].
 eapply SourceInstallComputedArray.replied;[eapply SourcePromiseFineHistory.history;[exact Parts|exact History]|exact At|exact Reply].
Qed.
Theorem stored stride programs visits after endpoint key cell packet:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->In endpoint visits->
 nth_error(records endpoint)key=Some cell->SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet)->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(promises after)key.
Proof.
 intros Parts Run Member At Stored;destruct(record_at stride programs visits after endpoint Run Member)as[events History].
 pose proof(SourcePromiseFineHistory.history mode fuel pins ds hash parts _ _ _ _ Parts History)as Computed.
 pose proof(proj1(SourceInstallComputedArray.initialized SourceParallelInstallBody.Packet(SourcePromiseFineHistory.expected mode fuel pins ds hash parts(promises after))(length ds)events(records endpoint)Computed)key cell At)as Invariant.
 destruct Invariant as[Valid[[value[Good Correct]]Pending]].
 unfold SourceTypedRefProtocol.Good in Good;rewrite Stored in Good;destruct Good as[Equal Owners].
 apply Correct;symmetry;exact Equal.
Qed.
End Program.
End SourceParallelCallerHistory.
