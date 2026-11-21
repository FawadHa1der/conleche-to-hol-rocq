(** Every monitored transition whose joined-task status is healthy is a
    real rich task step or a stutter. Failed task joins are excluded by
    their actual recorded error, not by an assumed worker success flag. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolMonitoredFailure SourcePoolTimedTasks
 SourcePoolTimedProjection SourcePoolWaitResults SourceDiagnosticPoolTasks.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredProjection.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module W:=SourcePoolWaitResults.
Definition base s:=T.tasks(M.timed s).
Definition Step core fe pcs s out:=base out=base s \/ exists action,B.step core fe pcs action(base s)=Some(base out).
Theorem step core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->W.failure(M.waited out)=None->Step core fe pcs s out.
Proof.
 intro Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;
 try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.waited W.add W.failure]in*;try intro;try discriminate.
 all:unfold Step,base;cbn[M.timed T.tasks T.withTasks].
 all:first[left;reflexivity|
   match goal with H:T.step ?c ?f ?ps ?a ?before=Some ?after|-_=>
     exact(SourcePoolTimedProjection.step_projection c f ps a before after H)end|
   right;exists B.Wait;assumption].
Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 W.failure(M.waited out)=None->B.Runs core fe pcs(base s)(base out).
Proof.
 intro Run;induction Run;intro Healthy;[constructor|].
 pose proof(SourcePoolMonitoredFailure.runs _ _ _ _ _ _ _ _ Run Healthy)as MidHealthy.
 destruct(step _ _ _ _ _ _ _ _ _ H MidHealthy)as[Same|[a Advance]].
 - rewrite Same in IHRun;apply IHRun;exact Healthy.
 - eapply B.more;[exact Advance|apply IHRun;exact Healthy].
Qed.
End SourcePoolMonitoredProjection.
Print Assumptions SourcePoolMonitoredProjection.runs.
