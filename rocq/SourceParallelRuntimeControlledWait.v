(** Literal waitDone control in the common runtime: the array test and
    first read, clock, waiting-reference write, mutex acquisition, repeated
    read/sleep/reacquire, unlock/reset, final clock and exact counter callback.
    Every record/reference call executes its existing primitive protocol.
    The environment below is explicit shared-machine interference while the
    commit waits for a lock or wakeup. The enclosing source worker/task PCs
    still have to select those environmental instructions; no fairness or
    eventual wakeup, returning read, or successful result is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeWaitPrimitives SourceParallelRuntimeReferences SourceParallelRuntimeAppend
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseRecordCall
 SourcePromiseForeignScheduler SourcePromiseSignalInstruction SourceParallelInstallBody
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSwapFinishControl SourceTypedRefModifyControl
 SourceSchedulerMutex SourceParallelInstallTiming SourceParallelWaitCounters.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledWait.
Inductive Control:=Start|FirstRead|StartClock|SetWaiting(started:nat)|LockRequest(started:nat)
 |Acquiring(started:nat)|LockedRead(started:nat)|Sleep(started:nat)|Reacquiring(started:nat)
 |Unlock(started:nat)(packet:SourceParallelInstallBody.Packet)|ResetWaiting(started:nat)(packet:SourceParallelInstallBody.Packet)
 |EndClock(started:nat)(packet:SourceParallelInstallBody.Packet)|Account(started finished:nat)(packet:SourceParallelInstallBody.Packet)
 |Done(result:option SourceParallelInstallBody.Packet).
Definition carried c:=match c with
 |Unlock _ p|ResetWaiting _ p|EndClock _ p|Account _ _ p=>Some p
 |Done answer=>answer|_=>None end.
Definition blocked c:=match c with Acquiring _|Reacquiring _=>True|_=>False end.
Section Result.
Context(T:Type).
Record State:=state{machine:SourceParallelCallerMachine.State T;control:Control}.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Read before out answer:=SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state out(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked answer))).
Inductive Step:State->State->Prop:=
 |missing:forall s,nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s)))key=None->Step(state s Start)(state s(Done None))
 |present:forall s cell,nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s)))key=Some cell->Step(state s Start)(state s FirstRead)
 |first_read:forall s out answer,Read s out answer->
   Step(state s FirstRead)(state(SourceParallelCallerMachine.scheduled T s out)(match answer with Some p=>Done(Some p)|None=>StartClock end))
 |start_clock:forall s time,SourceParallelInstallTiming.Clock time->Step(state s StartClock)(state s(SetWaiting time))
 |set_waiting:forall s started events raw old,
   SourceTypedRefSwapFinishControl.Call nat unit owner(S key)(SourceParallelRuntimeWaitPrimitives.wait T s)events raw old->
   Step(state s(SetWaiting started))(state(SourceParallelRuntimeWaitPrimitives.waited T s raw)(LockRequest started))
 |lock_request:forall s started raw,SourceSchedulerMutex.begin owner(SourceParallelRuntimeWaitPrimitives.mutex T s)=Some raw->
   Step(state s(LockRequest started))(state(SourceParallelRuntimeWaitPrimitives.locked T s raw)(Acquiring started))
 |lock_acquire:forall s started raw,SourceSchedulerMutex.acquire owner(SourceParallelRuntimeWaitPrimitives.mutex T s)=Some raw->
   Step(state s(Acquiring started))(state(SourceParallelRuntimeWaitPrimitives.locked T s raw)(LockedRead started))
 |locked_read:forall s started out answer,Read s out answer->
   Step(state s(LockedRead started))(state(SourceParallelCallerMachine.scheduled T s out)(match answer with Some p=>Unlock started p|None=>Sleep started end))
 |sleep:forall s started raw,SourceSchedulerMutex.wait owner(SourceParallelRuntimeWaitPrimitives.mutex T s)=Some raw->
   Step(state s(Sleep started))(state(SourceParallelRuntimeWaitPrimitives.locked T s raw)(Reacquiring started))
 |reacquire:forall s started raw,SourceSchedulerMutex.acquire owner(SourceParallelRuntimeWaitPrimitives.mutex T s)=Some raw->
   Step(state s(Reacquiring started))(state(SourceParallelRuntimeWaitPrimitives.locked T s raw)(LockedRead started))
 |unlock:forall s started packet raw,SourceSchedulerMutex.unlock owner(SourceParallelRuntimeWaitPrimitives.mutex T s)=Some raw->
   Step(state s(Unlock started packet))(state(SourceParallelRuntimeWaitPrimitives.locked T s raw)(ResetWaiting started packet))
 |reset_waiting:forall s started packet events raw old,
   SourceTypedRefSwapFinishControl.Call nat unit owner 0(SourceParallelRuntimeWaitPrimitives.wait T s)events raw old->
   Step(state s(ResetWaiting started packet))(state(SourceParallelRuntimeWaitPrimitives.waited T s raw)(EndClock started packet))
 |end_clock:forall s started packet time,SourceParallelInstallTiming.Clock time->
   Step(state s(EndClock started packet))(state s(Account started time packet))
 |account:forall s started finished packet events raw actual,
   SourceTypedRefModifyControl.Call(list nat)unit owner(SourceParallelWaitCounters.callback started finished)(SourceParallelCallerMachine.counters T s)events raw actual->
   Step(state s(Account started finished packet))(state(SourceParallelRuntimeReferences.counters_changed T s raw)(Done(Some packet)))
 |interleave:forall s out phase,blocked phase->
   SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller T s)out->
   SourcePromiseCallerScheduler.pending out owner=SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T s)owner->
   (SourcePromiseCallerScheduler.shared out=SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s) \/
    SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))(SourcePromiseCallerScheduler.shared out))->
   SourceTypedRefProtocol.cell(SourcePromiseSignalInstruction.wait out)=SourceTypedRefProtocol.cell(SourceParallelRuntimeWaitPrimitives.wait T s)->
   SourceTypedRefProtocol.threads(SourcePromiseSignalInstruction.wait out)owner=SourceTypedRefProtocol.threads(SourceParallelRuntimeWaitPrimitives.wait T s)owner->
   (SourceSchedulerMutex.threads(SourcePromiseSignalInstruction.mutex out)owner=SourceSchedulerMutex.threads(SourceParallelRuntimeWaitPrimitives.mutex T s)owner \/
    SourceSchedulerMutex.threads(SourceParallelRuntimeWaitPrimitives.mutex T s)owner=SourceSchedulerMutex.Sleeping /\
    SourceSchedulerMutex.threads(SourcePromiseSignalInstruction.mutex out)owner=SourceSchedulerMutex.Reacquiring)->
   Step(state s phase)(state(SourceParallelCallerMachine.scheduled T s out)phase).
Theorem actual_one before after:Step before after->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(machine before)visits(machine after).
Proof.
 intro Run;destruct Run as[s Missing|s cell At|s out answer ReadCall|s time Clock|
 s started events raw old Write|s started raw Request|s started raw Acquire|s started out answer ReadCall|
 s started raw Sleeping|s started raw Acquire|s started packet raw Release|s started packet events raw old Write|
 s started packet time Clock|s started finished packet events raw actual Modify|s out phase Blocked Actual Pending Foreign Cell Thread Mutex];cbn[machine].
 - exists[s];constructor.
 - exists[s];constructor.
 - exact(SourceParallelRuntimeWaitPrimitives.read T mode fuel pins ds hash parts base gate jobs owner key s out answer ReadCall).
 - exists[s];constructor.
 - exact(SourceParallelRuntimeWaitPrimitives.wait_lift T mode fuel pins ds hash parts base gate jobs _ _ _(SourceTypedRefSwapFinishControl.actual nat unit owner(S key)_ _ _ _ Write)s eq_refl).
 - eexists;eapply SourceParallelRuntimeMachine.more;[apply SourceParallelRuntimeWaitPrimitives.mutex_one;eapply SourceSchedulerMutex.request;exact Request|constructor].
 - eexists;eapply SourceParallelRuntimeMachine.more;[apply SourceParallelRuntimeWaitPrimitives.mutex_one;eapply SourceSchedulerMutex.lock;exact Acquire|constructor].
 - exact(SourceParallelRuntimeWaitPrimitives.read T mode fuel pins ds hash parts base gate jobs owner key s out answer ReadCall).
 - eexists;eapply SourceParallelRuntimeMachine.more;[apply SourceParallelRuntimeWaitPrimitives.mutex_one;eapply SourceSchedulerMutex.sleep;exact Sleeping|constructor].
 - eexists;eapply SourceParallelRuntimeMachine.more;[apply SourceParallelRuntimeWaitPrimitives.mutex_one;eapply SourceSchedulerMutex.lock;exact Acquire|constructor].
 - eexists;eapply SourceParallelRuntimeMachine.more;[apply SourceParallelRuntimeWaitPrimitives.mutex_one;eapply SourceSchedulerMutex.release;exact Release|constructor].
 - exact(SourceParallelRuntimeWaitPrimitives.wait_lift T mode fuel pins ds hash parts base gate jobs _ _ _(SourceTypedRefSwapFinishControl.actual nat unit owner 0 _ _ _ _ Write)s eq_refl).
 - exists[s];constructor.
 - exact(SourceParallelRuntimeReferences.counters_lift T mode fuel pins ds hash parts base gate jobs _ _ _
   (SourceTypedRefModifyControl.history(list nat)unit owner(SourceParallelWaitCounters.callback started finished)_ _ _ _ Modify)s eq_refl).
 - eexists;eapply SourceParallelRuntimeMachine.more;[apply SourceParallelRuntimeMachine.primitive;apply SourceParallelCallerMachine.scheduler;exact Actual|constructor].
Qed.
Inductive Runs:State->list State->State->Prop:=
 |done:forall s,Runs s[s]s
 |more:forall s mid visits out,Step s mid->Runs mid visits out->Runs s(s::visits)out.
Theorem endpoints before visits after:Runs before visits after->In before visits /\ In after visits.
Proof. intro Run;induction Run;cbn[In];[split;left;reflexivity|destruct IHRun;split;[left;reflexivity|right;assumption]]. Qed.
Theorem actual before visits after:Runs before visits after->exists raw,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(machine before)raw(machine after) /\
 (forall s,In s visits->In(machine s)raw).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest[tail[Tail Members]]].
 - exists[machine s];split;[constructor|intros q[Same|Never];[subst q;left;reflexivity|contradiction]].
 - destruct(actual_one s mid First)as[prefix Prefix].
   destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Tail)
   as(joined & Combined & Early & Late).
   exists joined;split;[exact Combined|intros q[Same|Inside]].
   + subst q;apply Early;exact(proj1(SourceParallelRuntimeAppend.endpoints T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)).
   + apply Late;apply Members;exact Inside.
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledWait.
Print Assumptions SourceParallelRuntimeControlledWait.actual.
