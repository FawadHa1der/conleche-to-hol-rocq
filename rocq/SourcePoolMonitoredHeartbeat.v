(** A complete finite successful heartbeat, including both clock replies,
    actual live reads, exact line output, flush and mutex release. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredSchedule SourcePoolMonitoredReadDrive
 SourcePoolMonitoredOutput SourcePoolGateInvariant SourcePoolLive SourcePoolLiveFacts SourcePoolProgressCounter SourceIOEffects SourceProcessEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredHeartbeat.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module A:=SourcePoolMonitoredSchedule.
Module G:=SourcePoolGateInvariant.
Module L:=SourcePoolLive.
Module C:=SourcePoolProgressCounter.
Theorem complete core fe pcs stride t0 s w k n started pc ms ns:
 G.Good s->T.phase(M.timed s)=T.Running started->nth_error(M.gates s)w=Some(M.Now k n)->nth_error pcs k=Some pc->
 exists out line,M.Runs core fe pcs stride t0 s
 [Response MonoMs(inr ms);Response MonoNanos(inr ns);
  Response(UnitOp(SourceProcessEffects.WriteStderr line))(inr tt);Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)]out /\
 nth_error(M.gates out)w=Some M.Ready /\ C.phase(M.counter out)=C.Unlocked /\
 M.timed out=M.timed s /\ M.live out=M.live s /\ M.waited out=M.waited s /\
 C.count(M.counter out)=C.count(M.counter s) /\ C.cell(M.counter out)=C.cell(M.counter s) /\ M.gates out=M.gates(M.setGate s w M.Ready).
Proof.
 intros Good Phase Gate Pc.
 set(first:=M.setGate s w(M.LiveNow k n ms)).
 assert(First:M.step core fe pcs stride t0(M.HeartbeatTime w ms)s=Some(first,[Response MonoMs(inr ms)])).
 {unfold M.step;rewrite Phase;unfold M.clock,M.heartbeatTime;rewrite Gate;reflexivity. }
 assert(AtFirst:nth_error(M.gates first)w=Some(M.LiveNow k n ms))by(exact(A.set_at _ _ _ _ Gate)).
 set(second:=M.setGate first w(M.Report k n ms ns L.reader)).
 assert(Second:M.step core fe pcs stride t0(M.LiveTime w ns)first=Some(second,[Response MonoNanos(inr ns)])).
 {unfold M.step;change(T.phase(M.timed first))with(T.phase(M.timed s));rewrite Phase;unfold M.clock,M.liveTime;rewrite AtFirst;reflexivity. }
 assert(AtSecond:nth_error(M.gates second)w=Some(M.Report k n ms ns L.reader))by(exact(A.set_at _ _ _ _ AtFirst)).
 destruct(SourcePoolMonitoredReadDrive.ready core fe pcs stride t0 w k n ms ns second L.reader started pc
 Phase AtSecond(SourcePoolLiveFacts.initial(M.live second))Pc)as[last[Read Finished]].
 set(line:=SourcePoolMonitoredReadDrive.output pcs t0 n ms ns second last pc).
 set(put:=M.setGate second w(M.Put k n line)).
 assert(AtPut:nth_error(M.gates put)w=Some(M.Put k n line))by(exact(A.set_at _ _ _ _ AtSecond)).
 assert(GoodPut:G.Good put).
 {eapply G.runs;[exact Read|exact(G.step _ _ _ _ _ _ _ _ _ (G.step _ _ _ _ _ _ _ _ _ Good First)Second)]. }
 destruct(SourcePoolMonitoredOutput.complete core fe pcs stride t0 put w k n line started GoodPut Phase AtPut)
 as[out[Output[Ready[Unlocked[Timed[Live[Waited[Count[Cell Gates]]]]]]]]].
 exists out,line;split.
 - exact(A.trans _ _ _ _ _ _ _ _ _ _ (A.one _ _ _ _ _ _ _ _ _ First)
   (A.trans _ _ _ _ _ _ _ _ _ _ (A.one _ _ _ _ _ _ _ _ _ Second)
     (A.trans _ _ _ _ _ _ _ _ _ _ Read Output))).
 - split;[exact Ready|split;[exact Unlocked|split;[exact Timed|split;[exact Live|split;[exact Waited|split;[exact Count|split;[exact Cell|]]]]]]].
   rewrite Gates;unfold put,second,first;cbn[M.gates M.setGate];rewrite !A.array_twice;reflexivity.
Qed.
End SourcePoolMonitoredHeartbeat.
Print Assumptions SourcePoolMonitoredHeartbeat.complete.
