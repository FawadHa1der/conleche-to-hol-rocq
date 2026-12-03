(** Uncompiled source draft. This prefix has one actual common runtime,
    an actor-indexed task-PC table, origin ledger, and typed drain reference.
    Spawned workers enter workerLoop with its literal empty statistics,
    no continuation and zero cursor. Retained keys enter tryTake; absent
    continuations enter the actual nextReady stop.get primitive sequence.
    Another worker's stop.get may change the physical stop cell while a
    claim waits. Only a caller projection can therefore erase that step.
    Cursor/count calls now have selected primitive PCs. The saturated wait,
    installation, commit, drain and result publication remain boundary PCs,
    not arbitrary callbacks. Cursor ghost/outer-local alignment and native
    initialization are separate obligations; this draft claims no completeness. Abstract actors are 0 for Main and S lane
    for workers; this is not a native task/thread/address identity claim. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceParallelReadWorkerProgram.
From ConLeche Require Import SourceParallelTaskEffects.
From ConLeche Require Import SourceParallelTaskRegistration.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseCallerAmbient.
From ConLeche Require Import SourcePromiseCallerPhysical.
From ConLeche Require Import SourceSchedulerQueueActorAmbientExecution.
From ConLeche Require Import SourceSchedulerCounterArrayCalls.
From ConLeche Require Import SourceSchedulerCounterTickProgress.
From ConLeche Require Import SourceSchedulerGlobalReady.
From ConLeche Require Import SourcePromiseSelectedQueuePrimitives.
From ConLeche Require Import SourcePromiseSelectedCursorPrimitives.
From ConLeche Require Import SourceSchedulerCursorCalls.
From ConLeche Require Import SourceSchedulerCursorRecordTicks.
From ConLeche Require Import SourceSchedulerQueueActorCursorEntry.
From ConLeche Require Import SourceSchedulerLocalCursor.
From ConLeche Require Import SourceSchedulerCounterCells.
From ConLeche Require Import SourceSchedulerGlobalState.
From ConLeche Require Import SourceSchedulerQueueActorCounterTicks.
From ConLeche Require Import SourceSchedulerQueueActorState.
From ConLeche Require Import SourceSchedulerQueueActorCallEntry.
From ConLeche Require Import SourceSchedulerQueueActorAmbientCalls.
From ConLeche Require Import SourceDeferredCallerProgram.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceInstallCallerControl.
From ConLeche Require Import SourceInstallPublicationControl.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerClaimMachine.
Definition Value:=SourceParallelReadWorkerProgram.Value.
Inductive WorkerPC:=
 |Loop(timing:SourceStats.WStats)(cont:option nat)(low high:nat)
 |TakeBegin(timing:SourceStats.WStats)(cont:option nat)(low high key:nat)
 |TakeWaiting(timing:SourceStats.WStats)(cont:option nat)(low high key:nat)
 |TakeReply(timing:SourceStats.WStats)(cont:option nat)(low high key:nat)(answer:bool)
 |StopBegin(timing:SourceStats.WStats)(low high:nat)
 |StopWaiting(timing:SourceStats.WStats)(low high:nat)
 |PopBoundary(timing:SourceStats.WStats)(low high:nat)
 |PopRunning(timing:SourceStats.WStats)(low high:nat)
 |CursorBoundary(timing:SourceStats.WStats)(low high:nat)
 |CursorWaiting(timing:SourceStats.WStats)(low high:nat)
 |CursorSelected(timing:SourceStats.WStats)(low high key:nat)
 |CountWaiting(timing:SourceStats.WStats)(low high key:nat)
 |WaitBoundary(timing:SourceStats.WStats)(low high:nat)
 |InstallBoundary(timing:SourceStats.WStats)(cont:option nat)(low high key:nat)
 |Returning(timing:SourceStats.WStats)(low high:nat).
Record Task:=task{origin:SourceParallelInstallTaskOrigins.Origin;workerPC:WorkerPC}.
Record State:=state{
 common:SourceParallelCallerMachine.State Value;
 workers:nat->option Task;
 origins:SourceParallelInstallTaskOrigins.Ledger;
 drainRef:SourceTypedRefProtocol.State SourceParallelTaskRegistration.Drain unit;
 mainPC:SourceParallelInstallSpawnPrefix.Phase}.
Definition caller s:=SourceParallelCallerMachine.caller Value(common s).
Definition records s:=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(caller s)).
Definition scheduler s:=SourceParallelInstallBody.scheduler
 (SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(caller s))).
Definition cursor s:=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(scheduler s).
Definition counts s:=SourceSchedulerGlobalState.counts SourceParallelInstallBody.Packet
 (SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(scheduler s)).
Definition put(table:nat->option Task)(actor:nat)(value:Task):=
 fun observer=>if observer=?actor then Some value else table observer.
Definition updated s actor value runtime:=
 state runtime(put(workers s)actor value)(origins s)(drainRef s)(mainPC s).
Definition stopped runtime raw:=SourceParallelCallerMachine.state Value
 (SourceParallelCallerMachine.caller Value runtime)(SourceParallelCallerMachine.live Value runtime)
 raw(SourceParallelCallerMachine.self Value runtime)(SourceParallelCallerMachine.counters Value runtime).
Definition recorded s actor key action next:=SourceParallelCallerMachine.scheduled Value(common s)
 (SourcePromiseCallerScheduler.recorded(caller s)action next
  (SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending(caller s))actor(Some key))).
Definition ticked s actor next:=SourceParallelCallerMachine.scheduled Value(common s)
 (SourcePromiseCallerScheduler.recorded(caller s)(SourcePromiseFineRecordAction.Tick actor)next
  (SourcePromiseCallerScheduler.pending(caller s))).
Definition queued s next:=SourceParallelCallerMachine.scheduled Value(common s)
 (SourcePromiseCallerAmbient.scheduled(caller s)next).
Definition resumed s actor:=SourceParallelCallerMachine.scheduled Value(common s)
 (SourcePromiseCallerScheduler.resumed(caller s)actor).
Definition initial ds hash base gate jobs stride programs:=state
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)
 (fun _=>None)[](SourceTypedRefProtocol.initial(SourceParallelTaskEffects.Return tt))
 SourceParallelInstallSpawnPrefix.Start.
Lemma put_same table actor value:put table actor value actor=Some value.
Proof. unfold put;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma put_other table actor value observer:observer<>actor->
 put table actor value observer=table observer.
Proof. intro Different;unfold put;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma stopped_caller runtime raw:
 SourceParallelCallerMachine.caller Value(stopped runtime raw)=SourceParallelCallerMachine.caller Value runtime.
Proof. reflexivity. Qed.
Definition Waiting s observer key:=exists birth timing cont low high,
 workers s observer=Some(task birth(TakeWaiting timing cont low high key)).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Inductive Step:State->nat->State->Prop:=
 |clock:forall s time,mainPC s=SourceParallelInstallSpawnPrefix.Start->
 Step s 0(state(common s)(workers s)(origins s)(drainRef s)
  (SourceParallelInstallSpawnPrefix.Spawning time 0[]))
 |spawn:forall s time lane handles,
 mainPC s=SourceParallelInstallSpawnPrefix.Spawning time lane handles->lane<jobs->
 Step s 0(state(common s)
  (put(workers s)(S lane)(task
   (SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated
    (SourceParallelInstallTaskOrigins.worker sharedId noMark lane))
   (Loop SourceStats.empty None 0 0)))
  (SourceParallelInstallTaskOrigins.allocate(origins s)lane sharedId noMark lane)(drainRef s)
  (SourceParallelInstallSpawnPrefix.Spawning time(S lane)(handles++[lane])))
 |spawn_done:forall s time handles,
 mainPC s=SourceParallelInstallSpawnPrefix.Spawning time jobs handles->
 Step s 0(state(common s)(workers s)(origins s)(drainRef s)
  (SourceParallelInstallSpawnPrefix.RegisterDrain time handles))
 |retained:forall s actor birth timing key low high,
 workers s actor=Some(task birth(Loop timing(Some key)low high))->
 Step s actor(updated s actor(task birth(TakeBegin timing(Some key)low high key))(common s))
 |search:forall s actor birth timing low high,
 workers s actor=Some(task birth(Loop timing None low high))->
 Step s actor(updated s actor(task birth(StopBegin timing low high))(common s))
 |missing:forall s actor birth timing cont low high key,
 workers s actor=Some(task birth(TakeBegin timing cont low high key))->
 nth_error(records s)key=None->
 Step s actor(updated s actor(task birth(Loop timing None low high))(common s))
 |invoke:forall s actor birth timing cont low high key next,
 workers s actor=Some(task birth(TakeBegin timing cont low high key))->
 SourcePromiseCallerScheduler.pending(caller s)actor=None->
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs key(SourcePromiseFineRecordAction.Claim actor)(scheduler s)=Some next->
 Step s actor(updated s actor(task birth(TakeWaiting timing cont low high key))
  (recorded s actor key(SourcePromiseFineRecordAction.Claim actor)next))
 |tick:forall s actor birth timing cont low high key next,
 workers s actor=Some(task birth(TakeWaiting timing cont low high key))->
 SourcePromiseCallerScheduler.pending(caller s)actor=Some key->
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs key(SourcePromiseFineRecordAction.Tick actor)(scheduler s)=Some next->
 Step s actor(updated s actor(task birth(TakeWaiting timing cont low high key))(ticked s actor next))
 |reply:forall s actor birth timing cont low high key cell answer,
 workers s actor=Some(task birth(TakeWaiting timing cont low high key))->
 SourcePromiseCallerScheduler.pending(caller s)actor=Some key->nth_error(records s)key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)actor=
  SourceTypedRefProtocol.Returned(inr answer)->
 Step s actor(updated s actor(task birth(TakeReply timing cont low high key answer))(resumed s actor))
 |consume:forall s actor birth timing cont low high key answer,
 workers s actor=Some(task birth(TakeReply timing cont low high key answer))->
 Step s actor(updated s actor(task birth(if answer then InstallBoundary timing cont low high key else Loop timing None low high))(common s))
 |stop_invoke:forall s actor birth timing low high raw,
 workers s actor=Some(task birth(StopBegin timing low high))->
 SourceTypedRefHistory.invoke bool unit actor SourceTypedRefHistory.Get(SourceParallelCallerMachine.stop Value(common s))=Some raw->
 Step s actor(updated s actor(task birth(StopWaiting timing low high))(stopped(common s)raw))
 |stop_tick:forall s actor birth timing low high raw event,
 workers s actor=Some(task birth(StopWaiting timing low high))->
 SourceTypedRefProtocol.tick actor(SourceParallelCallerMachine.stop Value(common s))=Some(raw,event)->
 Step s actor(updated s actor(task birth(StopWaiting timing low high))(stopped(common s)raw))
 |stop_reply:forall s actor birth timing low high answer,
 workers s actor=Some(task birth(StopWaiting timing low high))->
 SourceTypedRefProtocol.threads(SourceParallelCallerMachine.stop Value(common s))actor=SourceTypedRefProtocol.Returned(inl answer)->
 Step s actor(updated s actor(task birth(if answer then Returning timing low high else PopBoundary timing low high))(common s))
 |pop_enter:forall s actor birth timing low high previous,
 workers s actor=Some(task birth(PopBoundary timing low high))->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(scheduler s)actor=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet actor(scheduler s)->
 Step s actor(updated s actor(task birth(PopRunning timing low high))
  (queued s(SourceSchedulerQueueActorCallEntry.enter SourceParallelInstallBody.Packet SourceSchedulerQueueActorCallEntry.Pop actor(scheduler s))))
 |pop_primitive:forall s actor birth timing low high next,
 workers s actor=Some(task birth(PopRunning timing low high))->
 SourcePromiseSelectedQueuePrimitives.Step SourceParallelInstallBody.Packet hash base gate ds jobs actor(scheduler s)next->
 Step s actor(updated s actor(task birth(PopRunning timing low high))(queued s next))
 |pop_return:forall s actor birth timing low high answer,
 workers s actor=Some(task birth(PopRunning timing low high))->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(scheduler s)actor=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 Step s actor(updated s actor(task birth(match answer with
  |Some key=>TakeBegin timing None low high key|None=>CursorBoundary timing low high end))(common s))
 |cursor_local:forall s actor birth timing low high,
 workers s actor=Some(task birth(CursorBoundary timing low high))->low<high->
 Step s actor(updated s actor(task birth(CursorSelected timing low high low))(common s))
 |cursor_invoke:forall s actor birth timing low high raw,
 workers s actor=Some(task birth(CursorBoundary timing low high))->high<=low->
 SourceTypedRefHistory.invoke nat nat actor(SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim(length ds)))
  (SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(scheduler s))=Some raw->
 Step s actor(updated s actor(task birth(CursorWaiting timing low high))
  (queued s(SourceSchedulerCursorRecordTicks.move SourceParallelInstallBody.Packet(scheduler s)
   (SourceSchedulerLocalCursor.invoked(cursor s)raw))))
 |cursor_tick:forall s actor birth timing low high raw event,
 workers s actor=Some(task birth(CursorWaiting timing low high))->
 SourceTypedRefProtocol.tick actor(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(scheduler s))=Some(raw,event)->
 Step s actor(updated s actor(task birth(CursorWaiting timing low high))
  (queued s(SourceSchedulerCursorRecordTicks.move SourceParallelInstallBody.Packet(scheduler s)
   (SourceSchedulerLocalCursor.ticked(cursor s)raw event))))
 |cursor_reply:forall s actor birth timing low high key,
 workers s actor=Some(task birth(CursorWaiting timing low high))->
 SourceTypedRefProtocol.threads(SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet(scheduler s))actor=
  SourceTypedRefProtocol.Returned(inr key)->
 Step s actor(updated s actor(task birth(CursorSelected timing key(SourceSchedulerCursorCalls.next(length ds)key)key))(common s))
 |cursor_take:forall s actor birth timing low high key local cell next,
 workers s actor=Some(task birth(CursorSelected timing low high key))->key<length ds->
 SourceSchedulerLocalCursor.consume actor(cursor s)=Some(local,key)->
 nth_error(counts s)key=Some cell->SourceSchedulerCounterCells.request actor(Some key)cell=Some next->
 Step s actor(updated s actor(task birth(CountWaiting timing(S low)high key))
  (queued s(SourcePromiseSelectedCursorPrimitives.taken SourceParallelInstallBody.Packet(scheduler s)local key next)))
 |cursor_saturated:forall s actor birth timing low high key,
 workers s actor=Some(task birth(CursorSelected timing low high key))->length ds<=key->
 snd(SourceSchedulerLocalCursor.blocks(cursor s)actor)<=fst(SourceSchedulerLocalCursor.blocks(cursor s)actor)->
 Step s actor(updated s actor(task birth(WaitBoundary timing(S low)high))
  (queued s(SourceSchedulerCursorRecordTicks.move SourceParallelInstallBody.Packet(scheduler s)
   (SourceSchedulerLocalCursor.skip actor(cursor s)))))
 |count_tick:forall s actor birth timing low high key cell next event,
 workers s actor=Some(task birth(CountWaiting timing low high key))->
 nth_error(counts s)key=Some cell->SourceSchedulerCounterCells.advance actor cell=Some(next,event)->
 Step s actor(updated s actor(task birth(CountWaiting timing low high key))
  (queued s(SourcePromiseSelectedCursorPrimitives.counted SourceParallelInstallBody.Packet(scheduler s)key next event)))
 |count_reply:forall s actor birth timing low high key cell next index answer,
 workers s actor=Some(task birth(CountWaiting timing low high key))->
 nth_error(counts s)key=Some cell->SourceSchedulerCounterCells.deliver actor cell=Some(next,(index,answer))->
 Step s actor(updated s actor(task birth(if answer then TakeBegin timing None low high key else StopBegin timing low high))
  (queued s(SourcePromiseSelectedCursorPrimitives.received SourceParallelInstallBody.Packet(scheduler s)key next index answer))).
Inductive Runs:State->list nat->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall before actor mid actors after,Step before actor mid->Runs mid actors after->Runs before(actor::actors)after.
(** Only selected record/queue/cursor/count primitives can change the caller. In
    particular, all actual stop reference transitions retain the caller,
    even if their physical stop cell changes while a claim is suspended. *)
Theorem waiting_projection before actor after observer key:
 Step before actor after->Waiting before observer key->Waiting after observer key->
 caller after=caller before \/
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer(caller before)(caller after).
Proof.
 intro Run;destruct Run as[s time At|s time lane handles At Inside|s time handles At|
 s actor birth timing key0 low high At|s actor birth timing low high At|
 s actor birth timing cont low high key0 At Missing|
 s actor birth timing cont low high key0 next At Free Physical|
 s actor birth timing cont low high key0 next At Pending Physical|
 s actor birth timing cont low high key0 cell answer At Pending Cell Reply|
 s actor birth timing cont low high key0 answer At|
 s actor birth timing low high raw At Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high answer At Reply|
 s actor birth timing low high previous At Returned Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At Returned|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key0 At Reply|
 s actor birth timing low high key0 local cell next At Inside Take Cell Request|
 s actor birth timing low high key0 At Outside Empty|
 s actor birth timing low high key0 cell next event At Cell Tick|
 s actor birth timing low high key0 cell next index answer At Cell Reply];intros Before After;try(left;reflexivity).
 - assert(Different:observer<>actor).
   { intro Equal;subst observer;destruct Before as[b[t[c[l[h Bound]]]]];rewrite At in Bound;discriminate. }
   right;unfold caller,updated,recorded;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseConcreteRecordStep.foreign_invoke;[exact Different|reflexivity|exact Free|exact I|exact Physical].
 - right;unfold caller,updated,ticked;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseConcreteRecordStep.foreign_tick;exact Physical.
 - assert(Different:observer<>actor).
   { intro Equal;subst observer;destruct After as[b[t[c[l[h Bound]]]]].
     change(put(workers s)actor(task birth(TakeReply timing cont low high key0 answer))actor=
      Some(task b(TakeWaiting t c l h key)))in Bound.
     rewrite put_same in Bound;discriminate. }
   right;unfold caller,updated,resumed;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseCallerForeign.returned;[exact Different|exact Pending|exact Cell|exact Reply].
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedQueuePrimitives.entry;[exact Returned|exact Free].
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedQueuePrimitives.foreign;exact Queue.
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedCursorPrimitives.foreign;apply SourcePromiseSelectedCursorPrimitives.cursor_call;exact Invoke.
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.cursor_tick;exact Tick.
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.cursor_take;[exact Take|exact Cell|exact Request].
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedCursorPrimitives.foreign;apply SourcePromiseSelectedCursorPrimitives.cursor_skip;exact Empty.
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.count_tick;[exact Cell|exact Tick].
 - right;unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.count_reply;[exact Cell|exact Reply].
Qed.
(** Every selected physical scheduler transition is derived from the
    concrete step. This projection may erase stop-reference work, but
    the complete common runtime remains in the machine state. *)
Theorem caller_projection before actor after:
 Step before actor after->caller after=caller before \/
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(caller before)(caller after).
Proof.
 intro Run;destruct Run as[s time At|s time lane handles At Inside|s time handles At|
 s actor birth timing key0 low high At|s actor birth timing low high At|
 s actor birth timing cont low high key0 At Missing|
 s actor birth timing cont low high key0 next At Free Physical|
 s actor birth timing cont low high key0 next At Pending Physical|
 s actor birth timing cont low high key0 cell answer At Pending Cell Reply|
 s actor birth timing cont low high key0 answer At|
 s actor birth timing low high raw At Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high answer At Reply|
 s actor birth timing low high previous At Returned Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At Returned|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key0 At Reply|
 s actor birth timing low high key0 local cell next At Inside Take Cell Request|
 s actor birth timing low high key0 At Outside Empty|
 s actor birth timing low high key0 cell next event At Cell Tick|
 s actor birth timing low high key0 cell next index answer At Cell Reply];try(left;reflexivity).
 - right;unfold caller,updated,recorded;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseConcreteRecordStep.caller_invoke;[reflexivity|exact Free|exact I|exact Physical].
 - right;unfold caller,updated,ticked;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseConcreteRecordStep.caller_tick;exact Physical.
 - right;unfold caller,updated,resumed;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply SourcePromiseCallerScheduler.returned;[exact Pending|exact Cell|exact Reply].
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedQueuePrimitives.entry;[exact Returned|exact Free].
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedQueuePrimitives.foreign;exact Queue.
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedCursorPrimitives.foreign;apply SourcePromiseSelectedCursorPrimitives.cursor_call;exact Invoke.
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.cursor_tick;exact Tick.
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.cursor_take;[exact Take|exact Cell|exact Request].
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedCursorPrimitives.foreign;apply SourcePromiseSelectedCursorPrimitives.cursor_skip;exact Empty.
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.count_tick;[exact Cell|exact Tick].
 - right;
   unfold caller,updated,queued;cbn[common SourceParallelCallerMachine.caller SourceParallelCallerMachine.scheduled].
   eapply (SourcePromiseCallerForeign.actual mode fuel pins ds hash parts base gate jobs 0).
   eapply SourcePromiseSelectedCursorPrimitives.foreign;eapply SourcePromiseSelectedCursorPrimitives.count_reply;[exact Cell|exact Reply].
Qed.
Theorem caller_history before actors after:Runs before actors after->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(caller before)(caller after).
Proof.
 intro Run;induction Run as[s|s actor mid actors after First Rest Tail];[constructor|].
 destruct(caller_projection s actor mid First)as[Same|Actual].
 - rewrite<-Same;exact Tail.
 - eapply SourcePromiseCallerScheduler.more;[exact Actual|exact Tail].
Qed.
Theorem initialized_scheduler stride programs actors after:
 Runs(initial ds hash base gate jobs stride programs)actors after->
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(scheduler after).
Proof.
 intro Run;pose proof(caller_history _ _ _ Run)as History.
 exact(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs(caller after)History).
Qed.
(** The counter ghost mirror and array size are consequences of the
    initialized selected execution, not prerequisites on its caller. *)
Theorem initialized_counts stride programs actors after:
 Runs(initial ds hash base gate jobs stride programs)actors after->
 SourceSchedulerCounterArrayCalls.Valid(counts after) /\ length(counts after)=length ds.
Proof.
 intro Run;pose proof(initialized_scheduler stride programs actors after Run)as Physical.
 pose proof(SourceSchedulerQueueActorCursorEntry.global SourceParallelInstallBody.Packet hash base gate ds jobs
  (scheduler after)(proj1 Physical))as Global.
 exact(proj2(proj2 Global)).
Qed.
Theorem initialized_count_slot stride programs actors s key:
 Runs(initial ds hash base gate jobs stride programs)actors s->key<length ds->
 exists cell,nth_error(counts s)key=Some cell /\ SourceSchedulerCounterCells.Valid cell.
Proof.
 intros History Inside;destruct(initialized_counts stride programs actors s History)as[Cells Size].
 assert(Bound:key<length(counts s))by(rewrite Size;exact Inside).
 destruct(nth_error(counts s)key)as[cell|]eqn:At.
 - exists cell;split;[reflexivity|eapply SourceSchedulerCounterArrayCalls.member;[exact Cells|exact At]].
 - apply nth_error_Some in Bound;rewrite At in Bound;contradiction.
Qed.
(** These are values of the explicit abstract initialized references.
    They do not assert native allocation freshness or object identity. *)
Theorem initial_reference_values stride programs actor:
 SourceParallelCallerMachine.stop Value(common(initial ds hash base gate jobs stride programs))=
  @SourceTypedRefProtocol.initial bool unit false /\
 SourceSchedulerLocalCursor.reference(cursor(initial ds hash base gate jobs stride programs))=
  @SourceTypedRefProtocol.initial nat nat 0 /\
 SourceSchedulerLocalCursor.blocks(cursor(initial ds hash base gate jobs stride programs))actor=(0,0) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(scheduler(initial ds hash base gate jobs stride programs))actor=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None) /\
 counts(initial ds hash base gate jobs stride programs)=
  SourceSchedulerCounterArrayCalls.initial(SourceSchedulerGlobalReady.values hash base gate ds).
Proof. repeat split;reflexivity. Qed.
Theorem actual_count_answer stride programs actors s actor key cell next index answer:
 Runs(initial ds hash base gate jobs stride programs)actors s->nth_error(counts s)key=Some cell->
 SourceSchedulerCounterCells.deliver actor cell=Some(next,(index,answer))->
 exists value,SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)actor=
  SourceTypedRefProtocol.Returned(inr value) /\ answer=(value=?0).
Proof.
 intros History At Reply;destruct(initialized_counts stride programs actors s History)as[Cells Size].
 pose proof(SourceSchedulerCounterArrayCalls.member(counts s)key cell Cells At)as Valid.
 eapply SourcePromiseSelectedCursorPrimitives.delivered_value;[exact(proj1 Valid)|exact Reply].
Qed.
Theorem main_actor_absent before actor after:
 Step before actor after->workers before 0=None->workers after 0=None.
Proof.
 intro Run;destruct Run;intro Empty;cbn[workers updated];try exact Empty.
 - rewrite put_other;[exact Empty|discriminate].
 all:rewrite put_other;[exact Empty|intro Equal;subst actor;congruence].
Qed.
Theorem reachable_main_separation stride programs actors after:
 Runs(initial ds hash base gate jobs stride programs)actors after->workers after 0=None.
Proof.
 intro Run;assert(Empty:workers(initial ds hash base gate jobs stride programs)0=None)by reflexivity.
 revert Empty;induction Run;intro Empty;[exact Empty|apply IHRun;eapply main_actor_absent;eassumption].
Qed.
(** The source entry sets the exact workerLoop initial arguments; the
    actor and handle here are abstract allocated indices, not native IDs. *)
Theorem spawned_arguments s time lane handles:
 mainPC s=SourceParallelInstallSpawnPrefix.Spawning time lane handles->lane<jobs->
 exists after,Step s 0 after /\
 workers after(S lane)=Some(task
  (SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated
   (SourceParallelInstallTaskOrigins.worker sharedId noMark lane))(Loop SourceStats.empty None 0 0)) /\
 common after=common s /\ drainRef after=drainRef s /\ S lane<>0.
Proof.
 intros At Inside;eexists;split;[eapply spawn;[exact At|exact Inside]|].
 split;[apply put_same|repeat split;try reflexivity;discriminate].
Qed.
End Program.
End SourceParallelWorkerClaimMachine.
