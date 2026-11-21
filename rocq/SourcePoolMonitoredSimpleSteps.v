(** Clock, spawn and ordered successful wait steps in a constructed
    monitored execution. Wait reads the actual local statistics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredReady SourcePoolMonitoredSchedule
 SourcePoolTimedCounts SourcePoolTimedCanonical SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourcePoolWaitResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredSimpleSteps.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module R:=SourcePoolMonitoredReady.
Module A:=SourcePoolMonitoredSchedule.
Module W:=SourcePoolWaitResults.
Lemma with_timed core fe pcs action s next:R.Good s->T.step core fe pcs action(M.timed s)=Some next->R.Good(M.withTimed s next).
Proof.
 intros Good Step;pose proof Good as Parts;destruct Parts as[All[Size[Counter[Unlocked Healthy]]]].
 apply(R.frame s(M.withTimed s next));try assumption;try reflexivity.
 exact(R.local_size _ _ _ _ _ _ Step).
Qed.
Theorem start core fe pcs stride t0 s now next:R.Good s->T.phase(M.timed s)=T.Before->
 T.step core fe pcs(T.Start now)(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Phase Step;exists(M.withTimed s next),(T.events(T.Start now));split.
 - apply(A.one _ _ _ _ _(M.StartTime now));unfold M.step;rewrite Phase;unfold M.applyTimed,M.clock;rewrite Step;reflexivity.
 - split;[reflexivity|exact(with_timed _ _ _ _ _ _ Good Step)].
Qed.
Theorem spawn core fe pcs stride t0 s next started:R.Good s->T.phase(M.timed s)=T.Running started->
 T.step core fe pcs T.Spawn(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Phase Step;exists(M.withTimed s next),[];split.
 - apply(A.one _ _ _ _ _ M.Spawn);unfold M.step;rewrite Phase;unfold M.applyTimed,M.pure;rewrite Step;reflexivity.
 - split;[reflexivity|exact(with_timed _ _ _ _ _ _ Good Step)].
Qed.
Theorem after core fe pcs stride t0 s w now next started:R.Good s->T.phase(M.timed s)=T.Running started->
 T.step core fe pcs(T.AfterCheck w now)(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Phase Step;pose proof Step as Timed;unfold T.step in Timed;rewrite Phase in Timed;unfold T.afterClock in Timed.
 destruct(nth_error(Q.workers(B.pool(T.tasks(M.timed s))))w)as[worker|];[|discriminate].
 destruct(nth_error(T.locals(M.timed s))w)as[local|]eqn:Local;[|discriminate].
 pose proof(R.gate _ _ _ Good Local)as Gate.
 exists(M.withTimed s next),(T.events(T.AfterCheck w now));split.
 - apply(A.one _ _ _ _ _(M.AfterCheck w now));unfold M.step;rewrite Phase;unfold M.ready;rewrite Gate.
   unfold M.applyTimed,M.clock;rewrite Step;reflexivity.
 - split;[reflexivity|exact(with_timed _ _ _ _ _ _ Good Step)].
Qed.
Theorem wait core fe pcs stride t0 s next started:R.Good s->SourcePoolTimedCounts.Balanced(M.timed s)->
 T.phase(M.timed s)=T.Running started->T.step core fe pcs T.Wait(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Balanced Phase Step;pose proof Step as Timed;unfold T.step in Timed;rewrite Phase in Timed.
 destruct(B.wait(T.tasks(M.timed s)))as[taskNext|]eqn:Wait;[|discriminate].
 injection Timed;intro Next;subst next.
 pose proof Wait as Base;unfold B.wait in Base;destruct(B.waiting(T.tasks(M.timed s)))eqn:Waiting;[|discriminate].
 destruct(nth_error(Q.workers(B.pool(T.tasks(M.timed s))))(B.joined(T.tasks(M.timed s))))as[worker|]eqn:Worker;[|discriminate].
 destruct(SourcePoolTimedCanonical.lookup _ _ SourcePoolTimedCounts.Count _ _ Balanced _ _ Worker)as[local[Local Pair]].
 pose proof(R.gate _ _ _ Good Local)as Gate.
 set(out:=M.mkState(T.withTasks(M.timed s)taskNext)(M.live s)(M.counter s)(M.gates s)
   (W.add(M.waited s)(inr(Q.rows worker,T.stats local)))).
 exists out,[];split.
 - apply(A.one _ _ _ _ _ M.Wait);unfold M.step;rewrite Phase;unfold M.pure,M.wait;rewrite Waiting,Gate,Worker,Local,Wait;reflexivity.
 - split;[reflexivity|].
   pose proof Good as Parts;destruct Parts as[All[Size[Counter[Unlocked Healthy]]]].
   apply(R.frame s out);try assumption;try reflexivity.
Qed.
Theorem finish core fe pcs stride t0 s now next started:R.Good s->T.phase(M.timed s)=T.Running started->
 T.step core fe pcs(T.End now)(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Phase Step;pose proof Step as Timed;unfold T.step in Timed;rewrite Phase in Timed.
 unfold B.finish in Timed;destruct(B.waiting(T.tasks(M.timed s))&&
   (B.joined(T.tasks(M.timed s))=?length(Q.workers(B.pool(T.tasks(M.timed s))))))eqn:Guard;[|discriminate].
 destruct(forallb T.fresh(T.locals(M.timed s)));[|discriminate];injection Timed;intro Next;subst next.
 eexists;exists(T.events(T.End now));split.
 - apply(A.one _ _ _ _ _(M.EndTime now));unfold M.step;rewrite Phase;unfold M.clock,M.endTime;rewrite Phase,Guard;reflexivity.
 - split;[reflexivity|exact(with_timed _ _ _ _ _ _ Good Step)].
Qed.
End SourcePoolMonitoredSimpleSteps.
Print Assumptions SourcePoolMonitoredSimpleSteps.wait.
Print Assumptions SourcePoolMonitoredSimpleSteps.finish.
