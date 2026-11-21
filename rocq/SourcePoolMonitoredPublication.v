(** Complete the progress tail after a real checked row is published:
    clear the worker's live cell, enter the concrete counter critical
    section, finish or skip the heartbeat, and return the worker to Ready. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredSchedule
 SourcePoolGateInvariant SourcePoolProgressCounter SourcePoolMonitoredCritical SourcePoolLive.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredPublication.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module A:=SourcePoolMonitoredSchedule.
Module G:=SourcePoolGateInvariant.
Module C:=SourcePoolProgressCounter.
Module L:=SourcePoolLive.
Theorem complete core fe pcs stride t0 s w k started pc:
 G.Good s->C.Good(M.counter s)->C.phase(M.counter s)=C.Unlocked->
 T.phase(M.timed s)=T.Running started->nth_error(M.gates s)w=Some(M.GoIdle k)->nth_error pcs k=Some pc->
 exists out events,M.Runs core fe pcs stride t0 s events out /\
 nth_error(M.gates out)w=Some M.Ready /\ C.phase(M.counter out)=C.Unlocked /\
 G.Good out /\ C.Good(M.counter out) /\
 M.timed out=M.timed s /\ M.live out=L.idle w(M.live s) /\ M.waited out=M.waited s /\
 C.count(M.counter out)=S(C.count(M.counter s)) /\ M.gates out=M.gates(M.setGate s w M.Ready).
Proof.
 intros Good Counter Unlocked Phase Gate Pc.
 set(next:=M.setGate(M.withLive s(L.idle w(M.live s)))w(M.Lock k)).
 assert(Idle:M.step core fe pcs stride t0(M.Idle w)s=Some(next,[])).
 {unfold M.step;rewrite Phase;unfold M.pure,M.idle;rewrite Gate;reflexivity. }
 assert(NextGate:nth_error(M.gates next)w=Some(M.Lock k))by(exact(A.set_at _ _ _ _ Gate)).
 destruct(SourcePoolMonitoredCritical.complete core fe pcs stride t0 next w k started pc 0 0
   (G.step _ _ _ _ _ _ _ _ _ Good Idle)Counter Unlocked Phase NextGate Pc)
 as[out[events[Rest[Ready[UnlockedOut[GoodOut[CounterOut[Timed[Live[Waited[Count Gates]]]]]]]]]]].
 exists out,events;split.
 - exact(A.trans _ _ _ _ _ _ _ _ _ _ (A.one _ _ _ _ _ _ _ _ _ Idle)Rest).
 - split;[exact Ready|].
   split;[exact UnlockedOut|].
   split;[exact GoodOut|].
   split;[exact CounterOut|].
   split;[exact Timed|].
   split;[exact Live|].
   split;[exact Waited|].
   split;[exact Count|].
   rewrite Gates;unfold next;cbn[M.gates M.setGate M.withLive];rewrite A.array_twice;reflexivity.
Qed.
End SourcePoolMonitoredPublication.
Print Assumptions SourcePoolMonitoredPublication.complete.
