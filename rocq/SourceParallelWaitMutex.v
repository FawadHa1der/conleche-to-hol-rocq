(** Actual waitDone sleep, wake and reacquisition endpoints retain the
    shared records, promises and wait-announcement reference. Waking does
    not grant ownership; reacquisition still requires an available lock. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources
 SourceCommitMutexCalls SourceSchedulerMutex SourceSchedulerMutexFinite.
Unset Implicit Arguments.
Module SourceParallelWaitMutex.
Definition replace s mutex:=SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.waiting s)mutex.
Definition Frame s out:=SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.scheduler out=SourceParallelInstallBody.scheduler s /\ SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma ready who s mutex:SourceParallelWaitResources.Ready ds hash base gate jobs who s->
 SourceSchedulerMutex.Valid mutex->SourceSchedulerMutexFinite.Good mutex->SourceParallelWaitResources.Ready ds hash base gate jobs who(replace s mutex).
Proof.
 intros(Valid & Records & Release & Available & Good & OldValid & OldFinite)MutexValid MutexFinite.
 split;[exact Valid|split;[exact Records|split;[exact Release|split;[exact Available|split;[exact Good|split;assumption]]]]].
Qed.
Theorem sleep who s:SourceParallelWaitResources.Ready ds hash base gate jobs who s->SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex s)->exists out,
 SourceSchedulerMutex.wait who(SourceParallelInstallBody.mutex s)=Some(SourceParallelInstallBody.mutex out) /\
 SourceParallelWaitResources.Ready ds hash base gate jobs who out /\
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex out)=None /\
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex out)who=SourceSchedulerMutex.Sleeping /\ Frame s out.
Proof.
 intros Before Held;pose proof Before as Details;destruct Details as(Valid & Records & Release & Available & Good & MutexValid & MutexFinite).
 destruct(SourceCommitMutexCalls.sleep who(SourceParallelInstallBody.mutex s)MutexValid MutexFinite Held)as(mutex & Call & After & Finite & Owner & Thread).
 exists(replace s mutex);split;[exact Call|split;[apply ready;assumption|split;[exact Owner|split;[exact Thread|repeat split;reflexivity]]]].
Qed.
Theorem wake who s:SourceParallelWaitResources.Ready ds hash base gate jobs who s->
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex s)who=SourceSchedulerMutex.Sleeping->exists out,
 SourceSchedulerMutex.wake who(SourceParallelInstallBody.mutex s)=Some(SourceParallelInstallBody.mutex out) /\
 SourceParallelWaitResources.Ready ds hash base gate jobs who out /\
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex out)=SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s) /\
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex out)who=SourceSchedulerMutex.Reacquiring /\ Frame s out.
Proof.
 intros Before Sleeping;pose proof Before as Details;destruct Details as(Valid & Records & Release & Available & Good & MutexValid & MutexFinite).
 set(mutex:=SourceSchedulerMutex.local(SourceParallelInstallBody.mutex s)who SourceSchedulerMutex.Reacquiring).
 assert(Call:SourceSchedulerMutex.wake who(SourceParallelInstallBody.mutex s)=Some mutex)by(unfold SourceSchedulerMutex.wake;rewrite Sleeping;reflexivity).
 destruct(SourceSchedulerMutex.awakened who _ _ MutexValid Call)as(After & Owner & Thread).
 assert(Finite:SourceSchedulerMutexFinite.Good mutex)by(eapply SourceSchedulerMutexFinite.one;[eapply SourceSchedulerMutex.notify_one;exact Call|exact MutexFinite]).
 exists(replace s mutex);split;[exact Call|split;[apply ready;assumption|split;[exact Owner|split;[exact Thread|repeat split;reflexivity]]]].
Qed.
Theorem resume who s:SourceParallelWaitResources.Ready ds hash base gate jobs who s->
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex s)who=SourceSchedulerMutex.Reacquiring->exists out,
 SourceSchedulerMutex.acquire who(SourceParallelInstallBody.mutex s)=Some(SourceParallelInstallBody.mutex out) /\
 SourceParallelWaitResources.Ready ds hash base gate jobs who out /\ SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex out) /\ Frame s out.
Proof.
 intros Before Owner Thread;pose proof Before as Details;destruct Details as(Valid & Records & Release & Available & Good & MutexValid & MutexFinite).
 destruct(SourceCommitMutexCalls.resume who(SourceParallelInstallBody.mutex s)MutexValid MutexFinite Owner Thread)as(mutex & Call & After & Finite & Held).
 exists(replace s mutex);split;[exact Call|split;[apply ready;assumption|split;[exact Held|repeat split;reflexivity]]].
Qed.
End Program.
End SourceParallelWaitMutex.
Print Assumptions SourceParallelWaitMutex.sleep.
Print Assumptions SourceParallelWaitMutex.resume.
