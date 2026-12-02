(** Foreign instructions during the installer handshake. New wait-cell
    calls and caller-driven mutex operations belong to other actors; actual
    reference ticks and wake notifications may affect any thread. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerForeign SourcePromiseSignalInstruction
 SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceTypedRefProtocol
 SourceTypedRefHistory SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourcePromiseSignalForeign.
Inductive MutexStep(observer:nat):SourceSchedulerMutex.State->SourceSchedulerMutex.State->Prop:=
 |request:forall s actor out,observer<>actor->SourceSchedulerMutex.begin actor s=Some out->MutexStep observer s out
 |acquire:forall s actor out,observer<>actor->SourceSchedulerMutex.acquire actor s=Some out->MutexStep observer s out
 |release:forall s actor out,observer<>actor->SourceSchedulerMutex.unlock actor s=Some out->MutexStep observer s out
 |sleep:forall s actor out,observer<>actor->SourceSchedulerMutex.wait actor s=Some out->MutexStep observer s out
 |wake:forall s actor out,SourceSchedulerMutex.wake actor s=Some out->MutexStep observer s out
 |wake_all:forall s,MutexStep observer s(SourceSchedulerMutex.notify_all s)
 |empty:forall s,(forall actor,SourceSchedulerMutex.threads s actor<>SourceSchedulerMutex.Sleeping)->MutexStep observer s s.
Theorem mutex_actual observer before after:MutexStep observer before after->SourceSchedulerMutex.Step before after.
Proof.
 intro Run;destruct Run.
 - eapply SourceSchedulerMutex.request;exact H0.
 - eapply SourceSchedulerMutex.lock;exact H0.
 - eapply SourceSchedulerMutex.release;exact H0.
 - eapply SourceSchedulerMutex.sleep;exact H0.
 - eapply SourceSchedulerMutex.notify_one;exact H.
 - apply SourceSchedulerMutex.notify_everyone.
 - apply SourceSchedulerMutex.notify_empty;exact H.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Inductive Step:SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |other:forall s out,SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer s out->
   SourcePromiseSignalInstruction.wait out=SourcePromiseSignalInstruction.wait s->SourcePromiseSignalInstruction.mutex out=SourcePromiseSignalInstruction.mutex s->Step s out
 |wait_call:forall s actor op raw,observer<>actor->SourceTypedRefHistory.invoke nat unit actor op(SourcePromiseSignalInstruction.wait s)=Some raw->Step s(SourcePromiseSignalInstruction.reading s raw)
 |wait_tick:forall s actor raw event,SourceTypedRefProtocol.tick actor(SourcePromiseSignalInstruction.wait s)=Some(raw,event)->Step s(SourcePromiseSignalInstruction.reading s raw)
 |mutex:forall s raw,MutexStep observer(SourcePromiseSignalInstruction.mutex s)raw->Step s(SourcePromiseSignalInstruction.locking s raw).
Theorem actual before after:Step before after->SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intro Run;destruct Run as[s out Foreign Wait Mutex|s actor op raw Different Call|s actor raw event Tick|s raw Physical].
 - eapply SourcePromiseCallerForeign.actual;exact Foreign.
 - apply SourcePromiseCallerScheduler.unchanged;[eapply SourcePromiseClaimedScheduler.wait_cell;eapply SourceTypedRefHistory.call;exact Call|reflexivity].
 - apply SourcePromiseCallerScheduler.unchanged;[eapply SourcePromiseClaimedScheduler.wait_cell;eapply SourceTypedRefHistory.advance;exact Tick|reflexivity].
 - apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.commit_mutex;eapply mutex_actual;exact Physical|reflexivity].
Qed.
Theorem pending before after:Step before after->SourcePromiseCallerScheduler.pending after observer=SourcePromiseCallerScheduler.pending before observer.
Proof.
 intro Run;destruct Run;try reflexivity;eapply SourcePromiseCallerForeign.pending;exact H.
Qed.
End Program.
End SourcePromiseSignalForeign.
