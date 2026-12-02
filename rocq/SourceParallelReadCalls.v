(** Actual calls after a locked scheduler read use invariants of the
    extended runtime. No prefix of the older runtime is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelReadReferences
 SourceParallelCallerMachine SourceParallelRuntimeReferences SourceParallelRuntimeControlledStopRead
 SourceSchedulerControlledLockedRead SourcePromiseCallerLockedRead SourcePromiseCallerAmbient
 SourcePromiseCallerPhysical SourceParallelInstallBody SourceSchedulerQueueActorState
 SourceDeferredCallerProgram SourceTypedRefGetCall SourceTypedRefProtocol
 SourceSchedulerReadFramedProgress SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex
 SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceSchedulerRawDeferredState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadCalls.
Module R:=SourceParallelRuntimeReadMachine.
Module C:=SourceParallelCallerMachine.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem append before first middle:
 R.Trace T mode fuel pins ds hash parts base gate jobs before first middle->
 forall second after,R.Trace T mode fuel pins ds hash parts base gate jobs middle second after->
 exists visits,R.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intros second after Tail.
 - exists second;exact Tail.
 - destruct(IH second after Tail)as[joined Joined];exists(s::joined);eapply R.more;[exact First|exact Joined].
Qed.
Theorem stop_complete stride programs prefix owner before:
 R.Trace T mode fuel pins ds hash parts base gate jobs
 (C.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(C.stop T before)->
 exists after value,SourceParallelRuntimeControlledStopRead.Call T owner before after value /\
 SourceTypedRefGetCall.Available bool unit owner(C.stop T after).
Proof.
 intros Prefix Available.
 destruct(SourceParallelReadReferences.stop_initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as[stored Good].
 destruct(SourceTypedRefGetCall.complete bool unit owner(C.stop T before)stored Good Available)
  as[events[out[value[Read[Bound[Ready Last]]]]]].
 exists(SourceParallelRuntimeReferences.stop_changed T before out),value;split.
 - split;[exists events;exact Read|reflexivity].
 - exact Ready.
Qed.
Definition scheduler s:=SourcePromiseCallerPhysical.scheduler(C.caller T s).
Definition shared s:=SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(scheduler s).
Definition changed s physical:=C.scheduled T s(SourcePromiseCallerAmbient.scheduled(C.caller T s)physical).
Theorem read_complete owner before answer:
 R.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(scheduler before)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 exists after value,R.Read T ds hash base gate jobs owner before after value /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(scheduler after)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some value)) /\
 SourceSchedulerReadFramedProgress.Stable SourceParallelInstallBody.Packet(shared before)(shared after).
Proof.
 intros[Physical Pending]At.
 destruct(SourceSchedulerControlledLockedRead.complete SourceParallelInstallBody.Packet hash base gate ds jobs
  (scheduler before)owner answer Physical At)as[out[value[Call[Valid[Returned[Stable[History Others]]]]]]].
 exists(changed before out),value;split.
 - exists(SourcePromiseCallerAmbient.scheduled(C.caller T before)out);split.
   + exists out;split;[exact Call|reflexivity].
   + reflexivity.
 - split;[exact Returned|exact Stable].
Qed.
Theorem held_frame owner before after:
 SourceSchedulerReadFramedProgress.Stable SourceParallelInstallBody.Packet(shared before)(shared after)->
 R.Held T owner before->R.Held T owner after.
Proof.
 intros[Mutex Rest]Held;unfold R.Held,SourceSchedulerQueueActorMutexProtocol.phase,
 SourceSchedulerQueueActorMutexProtocol.mutex in *.
 change(SourceSchedulerMutex.threads
  (SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw SourceParallelInstallBody.Packet(shared after))))owner=SourceSchedulerMutex.Held).
 rewrite Mutex;exact Held.
Qed.
End Program.
End SourceParallelReadCalls.
Print Assumptions SourceParallelReadCalls.stop_complete.
Print Assumptions SourceParallelReadCalls.read_complete.
