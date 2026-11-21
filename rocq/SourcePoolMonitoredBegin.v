(** A real pre-check clock step can always complete its two live-cell
    writes and return to Ready. The writes use the measured start value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredReady
 SourcePoolMonitoredSchedule SourcePoolTimedSchedule SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences
 SourceDiagnosticPoolInterleaving SourcePoolLive SourcePoolProgressCounter SourcePoolWaitResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredBegin.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module R:=SourcePoolMonitoredReady.
Module A:=SourcePoolMonitoredSchedule.
Module L:=SourcePoolLive.
Module C:=SourcePoolProgressCounter.
Module W:=SourcePoolWaitResults.
Theorem complete core fe pcs stride t0 s w now next started:R.Good s->
 T.phase(M.timed s)=T.Running started->T.step core fe pcs(T.BeforeCheck w now)(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Phase Step;pose proof Step as LocalStep.
 unfold T.step in LocalStep;rewrite Phase in LocalStep;unfold T.beforeClock in LocalStep.
 destruct(w<?B.spawned(T.tasks(M.timed s)))eqn:Spawned;[|discriminate].
 destruct(nth_error(Q.workers(B.pool(T.tasks(M.timed s))))w)as[worker|]eqn:Worker;[|discriminate].
 destruct(nth_error(T.locals(M.timed s))w)as[[time stats]|]eqn:Local;[|discriminate].
 destruct(Q.control worker)as[p| |k|k observed result]eqn:Control;[destruct p| | |];destruct time;
 cbn[T.timing T.stats]in LocalStep;try discriminate.
 destruct(k<?observed)eqn:Eligible;[|discriminate];injection LocalStep;intro Next;subst next.
 pose proof(R.gate _ _ _ Good Local)as Gate.
 assert(Ready:M.ready s w=true)by(unfold M.ready;rewrite Gate;reflexivity).
 set(next:=T.withLocal(M.timed s)w(T.mkWorker(T.Started k now)stats)).
 change(T.step core fe pcs(T.BeforeCheck w now)(M.timed s)=Some next)in Step.
 assert(NewLocal:nth_error(T.locals next)w=Some(T.mkWorker(T.Started k now)stats))by(exact(SourcePoolTimedSchedule.set_at _ _ _ _ _ Local)).
 destruct(0<?stride)eqn:Enabled.
 - set(first:=M.setGate(M.withTimed s next)w(M.BeginStart k now)).
   set(second:=M.setGate(M.withLive first(L.start w now(M.live first)))w(M.BeginCurrent k)).
   set(last:=M.setGate(M.withLive second(L.active w k(M.live second)))w M.Ready).
   assert(First:M.step core fe pcs stride t0(M.BeforeCheck w now)s=Some(first,T.events(T.BeforeCheck w now))).
   {unfold M.step;rewrite Phase;unfold M.beforeCheck;rewrite Ready,Step,Enabled,NewLocal;reflexivity. }
   assert(FirstGate:nth_error(M.gates first)w=Some(M.BeginStart k now))by(exact(A.set_at _ _ _ _ Gate)).
   assert(Second:M.step core fe pcs stride t0(M.BeginTime w)first=Some(second,[])).
   {unfold M.step;change(T.phase(M.timed first))with(T.phase(M.timed s));rewrite Phase;unfold M.pure,M.beginStart;rewrite FirstGate;reflexivity. }
   assert(SecondGate:nth_error(M.gates second)w=Some(M.BeginCurrent k))by(exact(A.set_at _ _ _ _ FirstGate)).
   assert(Last:M.step core fe pcs stride t0(M.BeginCur w)second=Some(last,[])).
   {unfold M.step;change(T.phase(M.timed second))with(T.phase(M.timed s));rewrite Phase;unfold M.pure,M.beginCurrent;rewrite SecondGate;reflexivity. }
   assert(Gates:M.gates last=M.gates s).
   {unfold last,second,first;cbn[M.gates M.setGate M.withLive M.withTimed];rewrite !A.array_twice.
    exact(f_equal M.gates(A.set_same _ _ _ Gate)). }
   exists last,(T.events(T.BeforeCheck w now)++[]++[]);split.
   + exact(A.trans _ _ _ _ _ _ _ _ _ _(A.one _ _ _ _ _ _ _ _ _ First)
       (A.trans _ _ _ _ _ _ _ _ _ _(A.one _ _ _ _ _ _ _ _ _ Second)(A.one _ _ _ _ _ _ _ _ _ Last))).
   + split;[reflexivity|].
     destruct Good as[All[Size[Counter[Unlocked Healthy]]]].
     apply(R.frame s last);try assumption.
     * unfold R.Good;auto.
     * exact(R.local_size _ _ _ _ _ _ Step).
 - set(out:=M.withTimed s next).
   assert(One:M.step core fe pcs stride t0(M.BeforeCheck w now)s=Some(out,T.events(T.BeforeCheck w now))).
   {unfold M.step;rewrite Phase;unfold M.beforeCheck;rewrite Ready,Step,Enabled;reflexivity. }
   exists out,(T.events(T.BeforeCheck w now));split;[exact(A.one _ _ _ _ _ _ _ _ _ One)|split;[reflexivity|]].
   destruct Good as[All[Size[Counter[Unlocked Healthy]]]].
   apply(R.frame s out);try assumption.
   + unfold R.Good;auto.
   + reflexivity.
   + exact(R.local_size _ _ _ _ _ _ Step).
Qed.
End SourcePoolMonitoredBegin.
Print Assumptions SourcePoolMonitoredBegin.complete.
