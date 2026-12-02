(** Literal installer commit-wait handshake instructions. The branch reads
    the actual get reply; lock acquisition, unlock and notification remain
    separate primitive instructions. Foreign callers are added by the caller
    control layer, rather than hidden inside an assumed effect trace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourcePromiseSignalInstruction.
Inductive Control:=Begin|Waiting|Branch(value:nat)|LockRequest|Acquiring|Unlock|Notify|Done.
Record State:=state{machine:SourcePromiseCallerScheduler.State;control:Control}.
Definition wait s:=SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)).
Definition mutex s:=SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)).
Definition reading s raw:=SourcePromiseCallerScheduler.state(SourcePromiseFineSchedulerExecution.waiting(SourcePromiseCallerScheduler.shared s)raw)(SourcePromiseCallerScheduler.pending s).
Definition locking s raw:=SourcePromiseCallerScheduler.state(SourcePromiseFineSchedulerExecution.locked(SourcePromiseCallerScheduler.shared s)raw)(SourcePromiseCallerScheduler.pending s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Inductive Step:State->State->Prop:=
 |invoke:forall s raw,SourceTypedRefHistory.invoke nat unit owner SourceTypedRefHistory.Get(wait s)=Some raw->Step(state s Begin)(state(reading s raw)Waiting)
 |tick:forall s phase actor raw event,SourceTypedRefProtocol.tick actor(wait s)=Some(raw,event)->Step(state s phase)(state(reading s raw)phase)
 |returned:forall s value,SourceTypedRefProtocol.threads(wait s)owner=SourceTypedRefProtocol.Returned(inl value)->Step(state s Waiting)(state s(Branch value))
 |skip:forall s value,value<>S key->Step(state s(Branch value))(state s Done)
 |signal:forall s,Step(state s(Branch(S key)))(state s LockRequest)
 |request:forall s raw,SourceSchedulerMutex.begin owner(mutex s)=Some raw->Step(state s LockRequest)(state(locking s raw)Acquiring)
 |acquire:forall s raw,SourceSchedulerMutex.acquire owner(mutex s)=Some raw->Step(state s Acquiring)(state(locking s raw)Unlock)
 |release:forall s raw,SourceSchedulerMutex.unlock owner(mutex s)=Some raw->Step(state s Unlock)(state(locking s raw)Notify)
 |notify:forall s sleeper raw,SourceSchedulerMutex.wake sleeper(mutex s)=Some raw->Step(state s Notify)(state(locking s raw)Done)
 |empty:forall s,(forall sleeper,SourceSchedulerMutex.threads(mutex s)sleeper<>SourceSchedulerMutex.Sleeping)->Step(state s Notify)(state s Done).
Theorem projected before after:Step before after->machine after=machine before \/
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;destruct Run as[s raw Call|s phase actor raw event Tick|s value Reply|s value Different|s|s raw Begin|s raw Lock|s raw Unlock|s sleeper raw Wake|s Empty].
 - right;apply SourcePromiseCallerScheduler.unchanged;[eapply SourcePromiseClaimedScheduler.wait_cell;eapply SourceTypedRefHistory.call;exact Call|reflexivity].
 - right;apply SourcePromiseCallerScheduler.unchanged;[eapply SourcePromiseClaimedScheduler.wait_cell;eapply SourceTypedRefHistory.advance;exact Tick|reflexivity].
 - left;reflexivity.
 - left;reflexivity.
 - left;reflexivity.
 - right;apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.commit_mutex;eapply SourceSchedulerMutex.request;exact Begin|reflexivity].
 - right;apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.commit_mutex;eapply SourceSchedulerMutex.lock;exact Lock|reflexivity].
 - right;apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.commit_mutex;eapply SourceSchedulerMutex.release;exact Unlock|reflexivity].
 - right;apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.commit_mutex;eapply SourceSchedulerMutex.notify_one;exact Wake|reflexivity].
 - left;reflexivity.
Qed.
Theorem pending before after:Step before after->SourcePromiseCallerScheduler.pending(machine after)=SourcePromiseCallerScheduler.pending(machine before).
Proof. intro Run;destruct Run;reflexivity. Qed.
Theorem scheduler before after:Step before after->SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(machine after)))=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(machine before))).
Proof. intro Run;destruct Run;reflexivity. Qed.
Inductive Runs:State->State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem actual before after:Runs before after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[constructor|].
 destruct(projected s mid First)as[Same|One];[rewrite<-Same;exact IH|eapply SourcePromiseCallerScheduler.more;[exact One|exact IH]].
Qed.
Theorem pending_history before after:Runs before after->SourcePromiseCallerScheduler.pending(machine after)=SourcePromiseCallerScheduler.pending(machine before).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply pending;exact H]. Qed.
Theorem scheduler_history before after:Runs before after->SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(machine after)))=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(machine before))).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply scheduler;exact H]. Qed.
End Program.
End SourcePromiseSignalInstruction.
