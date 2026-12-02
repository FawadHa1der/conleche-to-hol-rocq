(** Construct the source-selected idle branch in the extended runtime.
    The true stop result skips the count read. A zero count really waits;
    its endpoint is Sleeping, with no assertion that a wake has happened.
    The actual final instruction also derives the returned queue caller
    and unowned mutex needed by the next iteration. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelReadIdleControl SourceParallelReadIdleMutexCalls
 SourceParallelReadCalls SourceParallelRuntimeReadMachine SourceParallelRuntimeIdleMutex
 SourceParallelRuntimeControlledStopRead SourceParallelCallerMachine SourceSchedulerNextReadyControl
 SourceSchedulerNextReadyIdleTrace SourceSchedulerQueueActorIdlePathFramed SourceSchedulerControlledIdleExit
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerRawDeferredState SourceSchedulerReadFramedProgress SourceSchedulerMutex
 SourceTypedRefGetCall SourceParallelInstallBody SourceDeferredCallerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadIdleReady.
Module I:=SourceParallelReadIdleControl.
Module Q:=SourceParallelReadCalls.
Module R:=SourceParallelRuntimeReadMachine.
Module C:=SourceParallelCallerMachine.
Module N:=SourceSchedulerNextReadyControl.
Module IT:=SourceSchedulerNextReadyIdleTrace.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem extend stride programs prefix before owner control events next after:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 I.Runs T ds hash base gate jobs owner control before events next after->exists visits,
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)visits after.
Proof.
 intros Prefix Run;destruct(I.runtime T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ Run)as[visits Actual].
 eapply Q.append;[exact Prefix|exact Actual].
Qed.
Theorem complete stride programs prefix owner low high before answer:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(C.stop T before)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T before)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 exists after stopped count,
 I.Runs T ds hash base gate jobs owner(N.mkState low high N.Request)before
  (IT.events stopped count)(IT.endpoint low high count)after /\
 SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(Q.shared T after)=
 SourceSchedulerControlledIdleExit.result_phase(SourceSchedulerQueueActorIdlePathFramed.sleeping count) /\
 SourceTypedRefGetCall.Available bool unit owner(C.stop T after) /\
 (exists answer,SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T after)owner=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T after))=None.
Proof.
 intros Prefix StopAvailable At Free Unowned.
 pose proof(R.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as BeforeValid.
 destruct(SourceParallelReadIdleMutexCalls.entry_complete T ds hash base gate jobs owner before answer BeforeValid At Free Unowned)
  as[waiting[locked[Request[Acquire[Held[Transaction[LockedAt StopSame]]]]]]].
 assert(Entry:I.Runs T ds hash base gate jobs owner(N.mkState low high N.Request)before
  [N.Requested;N.Acquired](N.mkState low high N.LockedStop)locked).
 { eapply I.more;[apply I.request;exact Request|eapply I.more;[apply I.acquire;exact Acquire|constructor]]. }
 destruct(extend stride programs prefix before owner _ _ _ _ Prefix Entry)as[entered Entered].
 assert(LockedAvailable:SourceTypedRefGetCall.Available bool unit owner(C.stop T locked))by(rewrite StopSame;exact StopAvailable).
 destruct(Q.stop_complete T mode fuel pins ds hash parts base gate jobs stride programs entered owner locked Entered LockedAvailable)
  as[read[stopped[Read ReadAvailable]]].
 assert(StopRun:I.Runs T ds hash base gate jobs owner(N.mkState low high N.LockedStop)locked
  [N.ReadStop stopped](N.mkState low high(if stopped then N.Unlock else N.LockedCount))read).
 { eapply I.more;[apply I.stop;exact Read|constructor]. }
 destruct(extend stride programs entered locked owner _ _ _ _ Entered StopRun)as[checked Checked].
 pose proof(R.initialized T mode fuel pins ds hash parts base gate jobs stride programs checked read Checked)as ReadValid.
 pose proof(SourceParallelRuntimeControlledStopRead.caller T owner locked read stopped Read)as CallerSame.
 assert(SharedSame:Q.shared T read=Q.shared T locked)by(unfold Q.shared,Q.scheduler;rewrite CallerSame;reflexivity).
 assert(ReadAt:SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(Q.scheduler T read)owner=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)).
 { unfold Q.scheduler;rewrite CallerSame;exact LockedAt. }
 assert(ReadHeld:R.Held T owner read).
 { unfold R.Held;rewrite CallerSame;exact Held. }
 assert(ReadTransaction:SourceSchedulerRawDeferredState.transaction SourceParallelInstallBody.Packet(Q.shared T read)=None)
  by(rewrite SharedSame;exact Transaction).
 destruct stopped.
 - destruct(SourceParallelReadIdleMutexCalls.exit_complete T ds hash base gate jobs owner read answer false ReadValid ReadAt ReadHeld ReadTransaction)
    as[out[Leave[OutAt[Phase[OutUnowned[OutTransaction OutStop]]]]]].
   exists out,true,None;split.
   + unfold IT.events,IT.reads,IT.endpoint,IT.I.sleeping;cbn[app];
     eapply I.more;[apply I.request;exact Request|eapply I.more;[apply I.acquire;exact Acquire|]].
     eapply I.more;[apply I.stop;exact Read|eapply I.more;[apply I.unlock;exact Leave|constructor]].
   + split;[exact Phase|split;[rewrite OutStop;exact ReadAvailable|split;[exists answer;exact OutAt|exact OutUnowned]]].
 - destruct(Q.read_complete T ds hash base gate jobs owner read answer ReadValid ReadAt)
    as[counted[value[Count[CountAt Stable]]]].
   assert(CountHeld:R.Held T owner counted)by(eapply Q.held_frame;[exact Stable|exact ReadHeld]).
   assert(CountTransaction:SourceSchedulerRawDeferredState.transaction SourceParallelInstallBody.Packet(Q.shared T counted)=None)
    by(rewrite(proj1(proj2(proj2 Stable)));exact ReadTransaction).
   assert(CountValid:R.Valid T ds hash base gate jobs counted).
   { eapply(R.one T mode fuel pins ds hash parts base gate jobs read counted);[eapply R.locked_read;[exact ReadHeld|exact Count]|exact ReadValid]. }
   destruct(SourceParallelReadIdleMutexCalls.exit_complete T ds hash base gate jobs owner counted(Some value)(value=?0)
    CountValid CountAt CountHeld CountTransaction)as[out[Leave[OutAt[Phase[OutUnowned[OutTransaction OutStop]]]]]].
   exists out,false,(Some value);split.
   + unfold IT.events,IT.reads,IT.endpoint,IT.I.sleeping;cbn[app];
     eapply I.more;[apply I.request;exact Request|eapply I.more;[apply I.acquire;exact Acquire|]].
     eapply I.more;[apply I.stop;exact Read|eapply I.more;[apply I.count;[exact ReadHeld|exact Count]|]].
     destruct(value=?0)eqn:Zero.
     * cbn[IT.endpoint IT.I.sleeping];rewrite ?Zero;eapply I.more;[apply I.wait;exact Leave|cbn[IT.endpoint IT.I.sleeping];rewrite ?Zero;constructor].
     * cbn[IT.endpoint IT.I.sleeping];rewrite ?Zero;eapply I.more;[apply I.unlock;exact Leave|cbn[IT.endpoint IT.I.sleeping];rewrite ?Zero;constructor].
   + split;[exact Phase|split].
     * rewrite OutStop;rewrite(proj1(proj2(R.read_frame T ds hash base gate jobs owner read counted value Count)));exact ReadAvailable.
     * split;[exists(Some value);exact OutAt|exact OutUnowned].
Qed.
End Program.
End SourceParallelReadIdleReady.
Print Assumptions SourceParallelReadIdleReady.complete.
