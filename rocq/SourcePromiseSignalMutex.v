(** The checked lock/unlock/notify primitive run executes the literal
    signal instructions. Finite progress here requires the actual mutex
    to be available; no scheduling fairness is inferred. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerResources SourcePromiseSignalInstruction
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceCommitSignalMutex SourceSchedulerMutex
 SourceSchedulerMutexFinite SourcePromiseClaimAcquired.
Unset Implicit Arguments.
Module SourcePromiseSignalMutex.
Section Local.
Variables(owner key:nat).
Theorem call before raw:SourceCommitSignalMutex.Run owner(SourcePromiseSignalInstruction.mutex before)raw->
 SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.LockRequest)(SourcePromiseSignalInstruction.state(SourcePromiseSignalInstruction.locking before raw)SourcePromiseSignalInstruction.Done).
Proof.
 intros[requested[locked[unlocked[Begin[Lock[Unlock Notify]]]]]].
 eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.request;exact Begin|].
 eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.acquire;exact Lock|].
 eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.release;exact Unlock|].
 destruct Notify as[s sleeper out Wake|s Empty].
 - eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.notify;exact Wake|constructor].
 - eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.empty;exact Empty|constructor].
Qed.
End Local.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex before)->SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex before)=None->
 exists after,SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state before SourcePromiseSignalInstruction.LockRequest)(SourcePromiseSignalInstruction.state after SourcePromiseSignalInstruction.Done) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex after)=None /\ SourceSchedulerMutex.threads(SourcePromiseSignalInstruction.mutex after)owner=SourceSchedulerMutex.Released /\
 SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before /\ SourcePromiseSignalInstruction.wait after=SourcePromiseSignalInstruction.wait before /\
 SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)).
Proof.
 intros Prefix Free Owner.
 destruct(SourcePromiseCallerResources.initialized mode fuel pins ds hash parts base gate jobs before Prefix)as[Wait[Valid Finite]].
 destruct(SourceCommitSignalMutex.complete owner(SourcePromiseSignalInstruction.mutex before)Valid Finite Free Owner)as[raw[Signal[AfterValid[AfterFinite[Unowned Released]]]]].
 pose proof(call owner key before raw Signal)as Run;set(after:=SourcePromiseSignalInstruction.locking before raw).
 exists after;split;[exact Run|split].
 - eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Run)].
 - split;[exact Unowned|split;[exact Released|split;[reflexivity|split;reflexivity]]].
Qed.
End Program.
End SourcePromiseSignalMutex.
