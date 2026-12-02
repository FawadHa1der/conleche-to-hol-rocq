(** Actual record-call progress in the common execution. The chosen
    schedule keeps the same live, stop, statistics and counter objects, and
    a successful peek constructs a receipt at its real visited endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelCallerTrace SourceParallelCallerReceipt
 SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseRecordProgress SourcePromiseRecordCallerState
 SourcePromisePublishFootprint SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourceParallelRecordProgress.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs prefix before command:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->exists visits after answer,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T after)(SourcePromiseRecordCall.Done answer)) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromisePublishFootprint.Frame(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Prefix Free.
 pose proof(SourceParallelCallerMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Initialized.
 destruct(SourcePromiseRecordProgress.complete mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T before)command Initialized Free)
 as(out & answer & CallRun & After & Available & Frame).
 pose proof(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ CallRun)as Actual.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Actual before eq_refl)as[visits Run].
 exists visits,(SourceParallelCallerMachine.scheduled T before out),answer;split;[exact Run|split;[exact CallRun|split;[exact Available|split;[exact Frame|]]]].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
Theorem peek stride programs prefix before:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->exists visits after result,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T after)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked result))) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromisePublishFootprint.Frame(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after) /\
 (forall packet,result=Some packet->SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet).
Proof.
 intros Prefix Free;destruct(complete stride programs prefix before SourcePromiseRecordCall.Peek Prefix Free)as(visits & after & answer & Run & CallRun & Available & Frame & Others).
 destruct(SourcePromiseRecordCallerState.kind mode fuel pins ds hash parts base gate jobs owner key SourcePromiseRecordCall.Peek _ _ _ CallRun)as[result Equal];subst answer.
 exists visits,after,result;split;[exact Run|split;[exact CallRun|split;[exact Available|split;[exact Frame|]]]].
 intros packet Equal;subst result;eapply SourceParallelCallerReceipt.read with(before:=before)(endpoint:=after)(owner:=owner).
 - eapply SourceParallelCallerTrace.first;exact Run.
 - eapply SourceParallelCallerTrace.last;exact Run.
 - exact CallRun.
Qed.
Theorem take stride programs prefix before:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->exists visits after answer,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T after)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken answer))) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromisePublishFootprint.Frame(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner.
Proof.
 intros Prefix Free;destruct(complete stride programs prefix before SourcePromiseRecordCall.Take Prefix Free)as(visits & after & result & Run & CallRun & Available & Frame & Others).
 destruct(SourcePromiseRecordCallerState.kind mode fuel pins ds hash parts base gate jobs owner key SourcePromiseRecordCall.Take _ _ _ CallRun)as[answer Equal];subst result.
 exists visits,after,answer;split;[exact Run|split;[exact CallRun|split;[exact Available|split;[exact Frame|]]]].
 exact(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ CallRun).
Qed.
End Program.
End SourceParallelRecordProgress.
