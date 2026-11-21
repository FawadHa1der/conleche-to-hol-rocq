(** The monitored pool executes the concrete protected counter protocol.
    Its two-step acquisition/increment and later write/release project to
    the already checked reference-backed critical-section history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks
 SourcePoolProgressCounter SourcePoolProgressInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredCounter.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolProgressCounter.
Theorem append s first mid last out:C.Runs s first mid->C.Runs mid last out->C.Runs s(first++last)out.
Proof. intro Run;induction Run;intro Rest;[exact Rest|cbn[app];eapply C.more;eauto]. Qed.
Theorem step core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->
 exists history,C.Runs(M.counter s)history(M.counter out).
Proof.
 intro Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[M.counter];eexists;eauto 4 using C.refl,C.more.
Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 exists history,C.Runs(M.counter s)history(M.counter out).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct(step _ _ _ _ _ _ _ _ _ H)as[first First];destruct IHRun as[last Last].
 exists(first++last);eapply append;eauto.
Qed.
Theorem initial_runs core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->
 C.Good(M.counter out) /\ exists history,C.Runs C.initial history(M.counter out) /\
 SourcePoolProgressInvariant.Increasing 0 history.
Proof.
 intro Run;destruct(runs _ _ _ _ _ _ _ _ Run)as[history Counter].
 destruct(SourcePoolProgressInvariant.runs _ _ _ Counter SourcePoolProgressInvariant.initial)as[Good Ordered].
 split;[exact Good|exists history;split;assumption].
Qed.
End SourcePoolMonitoredCounter.
Print Assumptions SourcePoolMonitoredCounter.initial_runs.
