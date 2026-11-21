(** A complete finite progress critical section. The counter increment
    executes the concrete reference protocol; reporting is driven to return
    and the mutex is released, whether a line is due or skipped. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredSchedule SourcePoolGateInvariant
 SourcePoolMonitoredCounter SourcePoolProgressCounter SourcePoolProgressInvariant SourcePoolProgressExecution
 SourcePoolMonitoredHeartbeat SourcePoolMonitoredUnlock SourceSerialHeartbeat SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredCritical.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module A:=SourcePoolMonitoredSchedule.
Module G:=SourcePoolGateInvariant.
Module C:=SourcePoolProgressCounter.
Lemma counter_good core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 C.Good(M.counter s)->C.Good(M.counter out).
Proof.
 intros Run Good;destruct(SourcePoolMonitoredCounter.runs _ _ _ _ _ _ _ _ Run)as[history Steps].
 exact(proj1(SourcePoolProgressInvariant.runs _ _ _ Steps Good)).
Qed.
Theorem complete core fe pcs stride t0 s w k started pc(ms ns:nat):
 G.Good s->C.Good(M.counter s)->C.phase(M.counter s)=C.Unlocked->
 T.phase(M.timed s)=T.Running started->nth_error(M.gates s)w=Some(M.Lock k)->nth_error pcs k=Some pc->
 exists out events,M.Runs core fe pcs stride t0 s events out /\
 nth_error(M.gates out)w=Some M.Ready /\ C.phase(M.counter out)=C.Unlocked /\
 G.Good out /\ C.Good(M.counter out) /\
 M.timed out=M.timed s /\ M.live out=M.live s /\ M.waited out=M.waited s /\
 C.count(M.counter out)=S(C.count(M.counter s)) /\ M.gates out=M.gates(M.setGate s w M.Ready).
Proof.
 intros Good Counter Unlocked Phase Gate Pc.
 destruct(SourcePoolProgressExecution.enter w(M.counter s)Counter Unlocked)
 as[locked[counted[history[Acquire[Bump[Owned[Count[CountedGood RefHistory]]]]]]]].
 set(next:=M.setGate(M.withCounter s counted)w(if SourceSerialHeartbeat.due stride(S(C.count(M.counter s)))
   then M.Now k(S(C.count(M.counter s)))else M.Unlock None)).
 assert(Enter:M.step core fe pcs stride t0(M.Acquire w)s=Some(next,[])).
 {unfold M.step;rewrite Phase;unfold M.pure,M.lock;rewrite Gate,Acquire,Bump;reflexivity. }
 pose proof(A.one _ _ _ _ _ _ _ _ _ Enter)as EnterRun.
 pose proof(G.step _ _ _ _ _ _ _ _ _ Good Enter)as GoodNext.
 destruct(SourceSerialHeartbeat.due stride(S(C.count(M.counter s))))eqn:Due.
 - assert(NextGate:nth_error(M.gates next)w=Some(M.Now k(S(C.count(M.counter s))))).
   {unfold next;exact(A.set_at _ _ _ _ Gate). }
   destruct(SourcePoolMonitoredHeartbeat.complete core fe pcs stride t0 next w k(S(C.count(M.counter s)))started pc ms ns GoodNext Phase NextGate Pc)
   as[out[line[Rest[Ready[UnlockedOut[Timed[Live[Waited[CountOut[Cell Gates]]]]]]]]]].
   pose proof(A.trans _ _ _ _ _ _ _ _ _ _ EnterRun Rest)as Trace.
   exists out;eexists;split;[exact Trace|split;[exact Ready|split;[exact UnlockedOut|split]]].
   + exact(G.runs _ _ _ _ _ _ _ _ Trace Good).
   + split;[exact(counter_good _ _ _ _ _ _ _ _ Trace Counter)|split;[exact Timed|split;[exact Live|split;[exact Waited|split]]]].
     * rewrite CountOut;exact Count.
     * rewrite Gates;unfold next;cbn[M.gates M.setGate M.withCounter];rewrite A.array_twice;reflexivity.
 - assert(NextGate:nth_error(M.gates next)w=Some(M.Unlock None)).
   {unfold next;exact(A.set_at _ _ _ _ Gate). }
   destruct(SourcePoolMonitoredUnlock.complete core fe pcs stride t0 next w started GoodNext Phase NextGate)
   as[out[Rest[Ready[UnlockedOut[Timed[Live[Waited[CountOut[Cell Gates]]]]]]]]].
   pose proof(A.trans _ _ _ _ _ _ _ _ _ _ EnterRun Rest)as Trace.
   exists out;eexists;split;[exact Trace|split;[exact Ready|split;[exact UnlockedOut|split]]].
   + exact(G.runs _ _ _ _ _ _ _ _ Trace Good).
   + split;[exact(counter_good _ _ _ _ _ _ _ _ Trace Counter)|split;[exact Timed|split;[exact Live|split;[exact Waited|split]]]].
     * rewrite CountOut;exact Count.
     * rewrite Gates;unfold next;cbn[M.gates M.setGate M.withCounter];rewrite A.array_twice;reflexivity.
Qed.
End SourcePoolMonitoredCritical.
Print Assumptions SourcePoolMonitoredCritical.complete.
