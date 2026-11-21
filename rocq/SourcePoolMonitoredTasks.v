(** Source checkPool with progress enabled or disabled. Each worker retains
    its own clock/check state. Live cell writes and report reads may
    interleave; the completed counter and stderr write/flush stay inside
    one owned critical section. A heartbeat IO error releases the mutex,
    stops that worker, and is consumed by the ordered task wait loop.
    Native task allocation, BaseMutex and pointer execution are separate
    runtime refinements; invalid/blocked scheduling actions yield None. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences
 SourceDiagnosticPoolInterleaving SourcePoolLive SourcePoolProgressCounter SourcePoolHeartbeat
 SourcePoolWaitResults SourcePoolWaitIO SourceSerialHeartbeat SourcePhaseText SourceStats
 SourceIOEffects SourceProcessEffects ExportRoundsSet.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module L:=SourcePoolLive.
Module C:=SourcePoolProgressCounter.
Module W:=SourcePoolWaitResults.
Module O:=SourceProcessEffects.
Inductive Gate:=Ready|BeginStart(k ts:nat)|BeginCurrent(k:nat)|GoIdle(k:nat)|Lock(k:nat)
 |Now(k n:nat)|LiveNow(k n ms:nat)|Report(k n ms ns:nat)(cursor:L.Reader)
 |Put(k n:nat)(line:Text)|Flush(k n:nat)|Unlock(error:option Text)|Failed(error:Text).
Record State:=mkState{timed:T.State;live:L.Live;counter:C.State;gates:list Gate;waited:W.Acc}.
Definition initial stride workers n:=mkState(T.initial workers n)
 (L.initial(if 0<?stride then workers else 0))C.initial(repeat Ready workers)W.initial.
Definition withTimed s next:=mkState next(live s)(counter s)(gates s)(waited s).
Definition setGate s w gate:=mkState(timed s)(live s)(counter s)
 (ExportRoundsSet.set Gate(gates s)w gate)(waited s).
Definition withLive s next:=mkState(timed s)next(counter s)(gates s)(waited s).
Definition withCounter s next:=mkState(timed s)(live s)next(gates s)(waited s).
Definition ready s w:=match nth_error(gates s)w with Some Ready=>true|_=>false end.
Definition applyTimed core fe pcs action s:=option_map(withTimed s)(T.step core fe pcs action(timed s)).
Definition beforeCheck core fe pcs stride w now s:=if ready s w then
 match T.step core fe pcs(T.BeforeCheck w now)(timed s)with
 |None=>None|Some out=>if 0<?stride then
   match nth_error(T.locals out)w with
   |Some local=>match T.timing local with T.Started k ts=>Some(setGate(withTimed s out)w(BeginStart k ts))|_=>None end
   |None=>None end else Some(withTimed s out)end else None.
Definition advance core fe pcs stride w s:=if ready s w then
 match nth_error(Q.workers(B.pool(T.tasks(timed s))))w with
 |None=>None|Some worker=>match T.step core fe pcs(T.Advance w)(timed s)with
   |None=>None|Some out=>match Q.control worker with
     |Q.Plain(P.Published k _ _)=>if 0<?stride then Some(setGate(withTimed s out)w(GoIdle k))else Some(withTimed s out)
     |_=>Some(withTimed s out)end end end else None.
Definition beginStart w s:=match nth_error(gates s)w with
 |Some(BeginStart k ts)=>Some(setGate(withLive s(L.start w ts(live s)))w(BeginCurrent k))|_=>None end.
Definition beginCurrent w s:=match nth_error(gates s)w with
 |Some(BeginCurrent k)=>Some(setGate(withLive s(L.active w k(live s)))w Ready)|_=>None end.
Definition idle w s:=match nth_error(gates s)w with
 |Some(GoIdle k)=>Some(setGate(withLive s(L.idle w(live s)))w(Lock k))|_=>None end.
Definition lock stride w s:=match nth_error(gates s)w with
 |Some(Lock k)=>match C.step(C.Acquire w)(counter s)with
   |Some(locked,_)=>match C.step(C.Bump w)locked with
     |Some(counted,C.Completed _ n)=>Some(setGate(withCounter s counted)w
       (if SourceSerialHeartbeat.due stride n then Now k n else Unlock None))
     |_=>None end
   |None=>None end
 |_=>None end.
Definition heartbeatTime w ms s:=match nth_error(gates s)w with
 |Some(Now k n)=>Some(setGate s w(LiveNow k n ms))|_=>None end.
Definition liveTime w ns s:=match nth_error(gates s)w with
 |Some(LiveNow k n ms)=>Some(setGate s w(Report k n ms ns L.reader))|_=>None end.
Definition reportRead pcs t0 w s:=match nth_error(gates s)w with
 |Some(Report k n ms ns cursor)=>match L.read ns(live s)cursor with
   |Some(next,_,_)=>Some(setGate s w(Report k n ms ns next))
   |None=>match nth_error pcs k with
     |Some pc=>Some(setGate s w(Put k n(SourcePoolHeartbeat.line n(List.length pcs)pc ms t0
       (L.render ns(List.length(L.current(live s)))(SourcePhaseText.checkLabel pcs)(L.seen cursor)))))
     |None=>None end end
 |_=>None end.
Definition reply(error:option Text):Reply UnitKind:=match error with None=>inr tt|Some error=>inl error end.
Definition put w error s:option(State*Trace):=match nth_error(gates s)w with
 |Some(Put k n line)=>let event:=Response(UnitOp(O.WriteStderr line))(reply error)in
   match error with
   |Some error=>Some(setGate s w(Unlock(Some error)),[event])
   |None=>match C.step(C.Write w)(counter s)with
     |Some(out,_)=>Some(setGate(withCounter s out)w(Flush k n),[event])|None=>None end end
 |_=>None end.
Definition flush w error s:option(State*Trace):=match nth_error(gates s)w with
 |Some(Flush _ _)=>Some(setGate s w(Unlock error),[Response(UnitOp O.FlushStderr)(reply error)])|_=>None end.
Definition unlock w s:=match nth_error(gates s)w with
 |Some(Unlock error)=>match C.step(C.Release w)(counter s)with
   |Some(out,_)=>Some(setGate(withCounter s out)w(match error with None=>Ready|Some error=>Failed error end))
   |None=>None end
 |_=>None end.
Definition wait s:option State:=let task:=T.tasks(timed s)in
 if B.waiting task then let w:=B.joined task in
 match nth_error(gates s)w,nth_error(Q.workers(B.pool task))w,nth_error(T.locals(timed s))w with
 |Some Ready,Some worker,Some local=>match B.wait task with
   |None=>None|Some out=>Some(mkState(T.withTasks(timed s)out)(live s)(counter s)(gates s)
     (W.add(waited s)(inr(Q.rows worker,T.stats local))))end
 |Some(Failed error),Some _,Some _=>Some(mkState
   (T.withTasks(timed s)(B.mkState(B.pool task)(B.spawned task)true(S w)(B.gathered task)))
   (live s)(counter s)(gates s)(W.add(waited s)(inl error)))
 |_,_,_=>None end else None.
Definition endTime now s:=let task:=T.tasks(timed s)in match T.phase(timed s)with
 |T.Running tStart=>if B.waiting task&&(B.joined task=?List.length(Q.workers(B.pool task)))then
   Some(withTimed s(T.mkState task(T.locals(timed s))(T.Ended tStart now)))else None
 |_=>None end.
Inductive Action:=StartTime(now:nat)|Spawn|Advance(w:nat)|BeforeCheck(w now:nat)|AfterCheck(w now:nat)
 |BeginTime(w:nat)|BeginCur(w:nat)|Idle(w:nat)|Acquire(w:nat)|HeartbeatTime(w now:nat)|LiveTime(w now:nat)
 |ReadLive(w:nat)|PutLine(w:nat)(error:option Text)|FlushLine(w:nat)(error:option Text)|UnlockWorker(w:nat)|Wait|EndTime(now:nat).
Definition pure(result:option State):option(State*Trace):=option_map(fun s=>(s,[]))result.
Definition clock(op:Op NatKind)now(result:option State):option(State*Trace):=
 option_map(fun s=>(s,[Response op(inr now)]))result.
Definition step core fe pcs stride t0 action s:option(State*Trace):=match T.phase(timed s),action with
 |T.Before,StartTime now=>clock MonoNanos now(applyTimed core fe pcs(T.Start now)s)
 |T.Running _,Spawn=>pure(applyTimed core fe pcs T.Spawn s)
 |T.Running _,Advance w=>pure(advance core fe pcs stride w s)
 |T.Running _,BeforeCheck w now=>clock MonoNanos now(beforeCheck core fe pcs stride w now s)
 |T.Running _,AfterCheck w now=>if ready s w then clock MonoNanos now(applyTimed core fe pcs(T.AfterCheck w now)s)else None
 |T.Running _,BeginTime w=>pure(beginStart w s)
 |T.Running _,BeginCur w=>pure(beginCurrent w s)
 |T.Running _,Idle w=>pure(idle w s)
 |T.Running _,Acquire w=>pure(lock stride w s)
 |T.Running _,HeartbeatTime w now=>clock MonoMs now(heartbeatTime w now s)
 |T.Running _,LiveTime w now=>clock MonoNanos now(liveTime w now s)
 |T.Running _,ReadLive w=>pure(reportRead pcs t0 w s)
 |T.Running _,PutLine w error=>put w error s
 |T.Running _,FlushLine w error=>flush w error s
 |T.Running _,UnlockWorker w=>pure(unlock w s)
 |T.Running _,Wait=>pure(wait s)
 |T.Running _,EndTime now=>clock MonoNanos now(endTime now s)
 |_,_=>None end.
Inductive Runs core fe pcs stride t0:State->Trace->State->Prop:=
 |refl:forall s,Runs core fe pcs stride t0 s[]s
 |more:forall s mid out action events after,step core fe pcs stride t0 action s=Some(mid,events)->
   Runs core fe pcs stride t0 mid after out->Runs core fe pcs stride t0 s(events++after)out.
Definition finish pcs s:=match T.phase(timed s)with
 |T.Ended tStart tEnd=>Some(SourcePoolWaitIO.report(List.length(Q.workers(B.pool(T.tasks(timed s)))))tStart tEnd(waited s),
   SourcePoolWaitIO.verdict pcs(waited s))
 |_=>None end.
End SourcePoolMonitoredTasks.
