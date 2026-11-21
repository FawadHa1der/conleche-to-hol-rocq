(** A monitored completion is reachable only after every spawned task has
    been waited. An unfinished scheduling prefix cannot yield a verdict. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourceDiagnosticPoolTasks.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredFinalized.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Lemma timed_unended core fe pcs action s out:
 (forall n,action<>T.End n)->T.step core fe pcs action s=Some out->
 forall a b,T.phase out<>T.Ended a b.
Proof.
 intros NotEnd Run;unfold T.step in Run;destruct(T.phase s)eqn:Phase;destruct action;try discriminate;
 try solve[exfalso;eapply NotEnd;reflexivity].
 all:cbv beta iota zeta delta[T.advance T.beforeClock T.afterClock T.withTasks T.withLocal option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;
 try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:cbn[T.phase]in*;intros;congruence.
Qed.
Definition Guard s:=let task:=T.tasks(M.timed s)in
 B.waiting task&&(B.joined task=?length(M.Q.workers(B.pool task)))=true.
Definition Finalized s:=forall a b,T.phase(M.timed s)=T.Ended a b->Guard s.
Theorem step core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->Finalized out.
Proof.
 intro Run;unfold M.step in Run;destruct(T.phase(M.timed s))eqn:Phase;destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;
 try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:unfold Finalized,Guard;cbn[M.timed T.phase T.tasks T.withTasks];intros;try discriminate;try assumption;try congruence.
 all:match goal with Run:T.step ?c ?f ?ps ?act ?before=Some ?after,
 Equal:T.phase ?after=T.Ended ?a ?b|-_=>
 exfalso;exact(timed_unended c f ps act before after ltac:(intros n Bad;discriminate)Run a b Equal)end.

Qed.
Theorem initial stride workers n:Finalized(M.initial stride workers n).
Proof. intros a b Impossible;discriminate. Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->Finalized s->Finalized out.
Proof. intro Run;induction Run;intro Valid;[exact Valid|apply IHRun;eapply step;exact H]. Qed.
End SourcePoolMonitoredFinalized.
Print Assumptions SourcePoolMonitoredFinalized.runs.
