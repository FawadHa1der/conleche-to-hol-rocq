(** Lift a real timed worker step and complete the progress tail exactly
    when it publishes a checked row. The row index is derived from the
    actual task history, rather than supplied as a reporting oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredReady
 SourcePoolMonitoredSchedule SourcePoolMonitoredPublication SourcePoolTaskPublicationIndex SourcePoolGateInvariant
 SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving SourcePoolProgressCounter SourcePoolWaitResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredAdvanceExecution.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module R:=SourcePoolMonitoredReady.
Module A:=SourcePoolMonitoredSchedule.
Module C:=SourcePoolProgressCounter.
Module W:=SourcePoolWaitResults.
Theorem complete core fe pcs stride t0 count s w next started:R.Good s->
 B.Runs core fe pcs(B.initial count(length pcs))(T.tasks(M.timed s))->
 T.phase(M.timed s)=T.Running started->T.step core fe pcs(T.Advance w)(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good History Phase Step;pose proof Step as Timed.
 unfold T.step in Timed;rewrite Phase in Timed;unfold T.advance in Timed.
 destruct(nth_error(Q.workers(B.pool(T.tasks(M.timed s))))w)as[worker|]eqn:Worker;[|discriminate].
 destruct(nth_error(T.locals(M.timed s))w)as[local|]eqn:Local;[|discriminate].
 destruct(T.allowed(Q.control worker)(T.timing local))eqn:Allowed;[|discriminate].
 destruct(B.advance core fe pcs w(T.tasks(M.timed s)))as[taskNext|]eqn:Task;[|discriminate].
 assert(PhaseNext:T.phase next=T.Running started)by(injection Timed;intro Equal;subst next;exact Phase).
 pose proof(R.gate _ _ _ Good Local)as Gate.
 assert(Ready:M.ready s w=true)by(unfold M.ready;rewrite Gate;reflexivity).
 assert(Ordinary:M.advance core fe pcs stride w s=Some(M.withTimed s next)->
   exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out).
 {intro Advance;exists(M.withTimed s next),[];split.
  - apply(A.one _ _ _ _ _(M.Advance w));unfold M.step;rewrite Phase;unfold M.pure;rewrite Advance;reflexivity.
  - split;[reflexivity|].
    destruct Good as[All[Size[Counter[Unlocked Healthy]]]].
    apply(R.frame s(M.withTimed s next));try assumption;try reflexivity.
    + unfold R.Good;auto.
    + exact(R.local_size _ _ _ _ _ _ Step). }
 destruct(Q.control worker)as[p| |k|k observed result]eqn:Control;[destruct p| | |].
 all:try solve[apply Ordinary;unfold M.advance;rewrite Ready,Worker,Step,Control;reflexivity].
 destruct(0<?stride)eqn:Enabled.
 2:{apply Ordinary;unfold M.advance;rewrite Ready,Worker,Step,Control,Enabled;reflexivity. }
 destruct(SourcePoolTaskPublicationIndex.published _ _ _ _ _ _ _ _ _ _ History Worker Control)as[pc Pc].
 set(first:=M.setGate(M.withTimed s next)w(M.GoIdle k)).
 assert(First:M.step core fe pcs stride t0(M.Advance w)s=Some(first,[])).
 {unfold M.step;rewrite Phase;unfold M.pure,M.advance;rewrite Ready,Worker,Step,Control,Enabled;reflexivity. }
 assert(FirstGate:nth_error(M.gates first)w=Some(M.GoIdle k))by(exact(A.set_at _ _ _ _ Gate)).
 pose proof Good as Parts;destruct Parts as[All[Size[Counter[Unlocked Healthy]]]].
 destruct(SourcePoolMonitoredPublication.complete core fe pcs stride t0 first w k started pc
   (SourcePoolGateInvariant.step _ _ _ _ _ _ _ _ _(R.linked s Good)First)
   Counter Unlocked PhaseNext FirstGate Pc)
 as[out[events[Rest[GateOut[UnlockedOut[LinkedOut[CounterOut[TimedOut[LiveOut[WaitedOut[CountOut GatesOut]]]]]]]]]]].
 assert(Gates:M.gates out=M.gates s).
 {rewrite GatesOut;unfold first;cbn[M.gates M.setGate M.withTimed];rewrite A.array_twice.
  exact(f_equal M.gates(A.set_same _ _ _ Gate)). }
 exists out,events;split;[exact(A.trans _ _ _ _ _ _ _ _ _ _(A.one _ _ _ _ _ _ _ _ _ First)Rest)|].
 split;[exact TimedOut|apply(R.frame s out);try assumption].
 - rewrite TimedOut;exact(R.local_size _ _ _ _ _ _ Step).
 - rewrite WaitedOut;exact Healthy.
Qed.
End SourcePoolMonitoredAdvanceExecution.
Print Assumptions SourcePoolMonitoredAdvanceExecution.complete.
