(** Joining a failed task cannot later become acceptance. The last IO error
    can replace an earlier error, but ordered waits never clear failure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolWaitResults SourcePoolWaitIO SourcePoolTimedTasks.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredFailure.
Module M:=SourcePoolMonitoredTasks.
Module W:=SourcePoolWaitResults.
Module T:=SourcePoolTimedTasks.
Theorem step core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->
 W.failure(M.waited out)=None->W.failure(M.waited s)=None.
Proof.
 intro Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;
 try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.waited W.add W.failure]in*;try intro;assumption||discriminate.

Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 W.failure(M.waited out)=None->W.failure(M.waited s)=None.
Proof. intro Run;induction Run;intro Healthy;[exact Healthy|eapply step;[exact H|apply IHRun;exact Healthy]]. Qed.
Theorem accepted pcs out rep:M.finish pcs out=Some(rep,inr tt)->W.failure(M.waited out)=None.
Proof.
 unfold M.finish;destruct(T.phase(M.timed out));try discriminate.
 unfold SourcePoolWaitIO.verdict;destruct(W.failure(M.waited out));intro Result;[discriminate|reflexivity].
Qed.
End SourcePoolMonitoredFailure.
Print Assumptions SourcePoolMonitoredFailure.runs.
Print Assumptions SourcePoolMonitoredFailure.accepted.
