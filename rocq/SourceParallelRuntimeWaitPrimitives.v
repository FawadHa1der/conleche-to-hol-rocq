(** The commit-wait reference and mutex use the same caller runtime as
    installation. These lifts preserve every unrelated runtime object;
    record reads retain their actual invocation and returned-value control. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerScheduler SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution
 SourceParallelInstallBody SourcePromiseSignalInstruction SourceTypedRefProtocol SourceTypedRefHistory
 SourceSchedulerMutex SourcePromiseRecordCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeWaitPrimitives.
Section Result.
Context(T:Type).
Definition wait(s:SourceParallelCallerMachine.State T):=SourcePromiseSignalInstruction.wait(SourceParallelCallerMachine.caller T s).
Definition mutex(s:SourceParallelCallerMachine.State T):=SourcePromiseSignalInstruction.mutex(SourceParallelCallerMachine.caller T s).
Definition waited(s:SourceParallelCallerMachine.State T)raw:=SourceParallelCallerMachine.scheduled T s(SourcePromiseSignalInstruction.reading(SourceParallelCallerMachine.caller T s)raw).
Definition locked(s:SourceParallelCallerMachine.State T)raw:=SourceParallelCallerMachine.scheduled T s(SourcePromiseSignalInstruction.locking(SourceParallelCallerMachine.caller T s)raw).
Lemma wait_same s:waited s(wait s)=s.
Proof. destruct s as[c live stop self counters];destruct c as[shared pending];destruct shared as[body workers];destruct body;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem wait_one s raw event:SourceTypedRefHistory.Step nat unit(wait s)event raw->
 SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs s(waited s raw).
Proof.
 intro Actual;apply SourceParallelRuntimeMachine.primitive;apply SourceParallelCallerMachine.scheduler;apply SourcePromiseCallerScheduler.unchanged.
 - eapply SourcePromiseClaimedScheduler.wait_cell;exact Actual.
 - reflexivity.
Qed.
Theorem wait_lift before events after:SourceTypedRefHistory.Runs nat unit before events after->forall s,wait s=before->
 exists visits,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs s visits(waited s after).
Proof.
 intro Run;induction Run as[before|before event mid events after First Rest IH];intros s Reference.
 - rewrite<-Reference,wait_same;exists[s];constructor.
 - destruct(IH(waited s mid)eq_refl)as[visits Tail];exists(s::visits);eapply SourceParallelRuntimeMachine.more.
   + eapply wait_one;rewrite Reference;exact First.
   + exact Tail.
Qed.
Theorem mutex_one s raw:SourceSchedulerMutex.Step(mutex s)raw->
 SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs s(locked s raw).
Proof.
 intro Actual;apply SourceParallelRuntimeMachine.primitive;apply SourceParallelCallerMachine.scheduler;apply SourcePromiseCallerScheduler.unchanged.
 - apply SourcePromiseClaimedScheduler.commit_mutex;exact Actual.
 - reflexivity.
Qed.
Theorem read owner key s out answer:
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T s)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))
 (SourcePromiseRecordCall.state out(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked answer)))->
 exists visits,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs s visits(SourceParallelCallerMachine.scheduled T s out).
Proof.
 intro Call;destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _
 (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)s eq_refl)as[visits Run].
 exists visits;apply SourceParallelRuntimeMachine.included;exact Run.
Qed.
End Program.
End Result.
End SourceParallelRuntimeWaitPrimitives.
Print Assumptions SourceParallelRuntimeWaitPrimitives.wait_lift.
Print Assumptions SourceParallelRuntimeWaitPrimitives.mutex_one.
