(** The real installer commitWait get observes the sleeping caller's
    announcement, performs lock/unlock/notifyOne and wakes that caller.
    The selected finite path preserves every other reference caller. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceTypedRefProtocol
 SourceTypedRefOccupiedGet SourceTypedRefGetCall SourceCommitSignalWake SourceCommitWaitSignal
 SourceCommitSignalMutex SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceParallelWaitWake.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete worker reader key s:
 SourceParallelWaitResources.Ready ds hash base gate jobs reader s->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting s)=Some(S key)->
 SourceTypedRefGetCall.Available nat unit worker(SourceParallelInstallBody.waiting s)->
 SourceCommitSignalMutex.Free worker(SourceParallelInstallBody.mutex s)->
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex s)reader=SourceSchedulerMutex.Sleeping->exists out,
 SourceCommitWaitSignal.Run worker key(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)(SourceParallelInstallBody.waiting out)(SourceParallelInstallBody.mutex out) /\
 SourceParallelWaitResources.Ready ds hash base gate jobs reader out /\
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex out)=None /\
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex out)reader=SourceSchedulerMutex.Reacquiring /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.scheduler out=SourceParallelInstallBody.scheduler s /\
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting out)=Some(S key) /\
 SourceTypedRefGetCall.Available nat unit worker(SourceParallelInstallBody.waiting out) /\
 SourceCommitSignalMutex.Free worker(SourceParallelInstallBody.mutex out).
Proof.
 intros(Valid & Records & Release & ReaderReady & (value & Good) & MutexValid & Finite)Cell WorkerReady Free Owner Sleeping.
 assert(Equal:S key=value)by(unfold SourceTypedRefProtocol.Good in Good;rewrite Cell in Good;exact(proj1 Good)).
 subst value.
 assert(Different:reader<>worker).
 { intro Equal;subst reader;destruct Free as[Idle|Released];rewrite Sleeping in Idle||rewrite Sleeping in Released;discriminate. }
 destruct(SourceTypedRefOccupiedGet.complete nat unit worker(SourceParallelInstallBody.waiting s)(S key)Good Cell WorkerReady)
 as(events & waitingOut & Get & Bound & AfterGood & AfterCell & AfterWorker & Others).
 destruct(SourceCommitSignalWake.complete worker reader(SourceParallelInstallBody.mutex s)MutexValid Finite Free Owner Sleeping)
 as(mutexOut & Signal & AfterMutex & AfterFinite & AfterOwner & Reacquiring & AfterFree).
 assert(AfterReader:SourceTypedRefGetCall.Available nat unit reader waitingOut).
 { unfold SourceTypedRefGetCall.Available;rewrite Others by exact Different;exact ReaderReady. }
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)waitingOut mutexOut).
 split;[eapply SourceCommitWaitSignal.signal;[exact Get|exact Signal]|split].
 - split;[exact Valid|split;[exact Records|split;[exact Release|split;[exact AfterReader|split;[exists(S key);exact AfterGood|split;assumption]]]]].
 - split;[exact AfterOwner|split;[exact Reacquiring|split;[reflexivity|split;[reflexivity|split;[exact AfterCell|split;assumption]]]]].
Qed.
End Program.
End SourceParallelWaitWake.
Print Assumptions SourceParallelWaitWake.complete.
