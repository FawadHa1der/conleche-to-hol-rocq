(** The successful ordered waits gather the same concrete worker rows as
    the audited task pool. Failed waits add no rows to either accumulator. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolTimedProjection
 SourcePoolWaitResults SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredRows.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module W:=SourcePoolWaitResults.
Definition Aligned s:=W.groups(M.waited s)=B.gathered(T.tasks(M.timed s)).
Lemma timed_advance core fe pcs w s out:T.advance core fe pcs w s=Some out->
 B.gathered(T.tasks out)=B.gathered(T.tasks s).
Proof.
 unfold T.advance;intro Run.
 destruct(nth_error(Q.workers(B.pool(T.tasks s)))w);[|discriminate].
 destruct(nth_error(T.locals s)w);[|discriminate].
 destruct(T.allowed(Q.control w0)(T.timing w1));[|discriminate].
 unfold B.advance in Run;destruct(w<?B.spawned(T.tasks s));[|discriminate].
 destruct(Q.tick core fe pcs w(B.pool(T.tasks s)));[|discriminate];inversion Run;reflexivity.
Qed.
Lemma timed_step core fe pcs action s out:action<>T.Wait->T.step core fe pcs action s=Some out->
 B.gathered(T.tasks out)=B.gathered(T.tasks s).
Proof.
 intros NotWait;unfold T.step;destruct(T.phase s);destruct action;intro Run;try discriminate.
 - inversion Run;reflexivity.
 - unfold B.spawn in Run;destruct(B.waiting(T.tasks s));[discriminate|].
   destruct(B.spawned(T.tasks s)<?length(Q.workers(B.pool(T.tasks s))));inversion Run;reflexivity.
 - exfalso;apply NotWait;reflexivity.
 - exact(timed_advance _ _ _ _ _ _ Run).
 - rewrite(SourcePoolTimedProjection.before_frame _ _ _ _ Run);reflexivity.
 - rewrite(SourcePoolTimedProjection.after_frame _ _ _ _ Run);reflexivity.
 - destruct(B.finish pcs(T.tasks s));[|discriminate];destruct(forallb T.fresh(T.locals s));[|discriminate].
   inversion Run;reflexivity.
Qed.
Lemma waited task worker out:nth_error(Q.workers(B.pool task))(B.joined task)=Some worker->
 B.wait task=Some out->B.gathered out=Q.rows worker::B.gathered task.
Proof.
 intros At Run;unfold B.wait in Run;destruct(B.waiting task);[|discriminate];rewrite At in Run.
 destruct(Q.done worker);[|discriminate];inversion Run;reflexivity.
Qed.
Theorem step core fe pcs stride t0 action s out events:Aligned s->
 M.step core fe pcs stride t0 action s=Some(out,events)->Aligned out.
Proof.
 intros Align Run;unfold M.step in Run;destruct(T.phase(M.timed s));destruct action;try discriminate.
 all:cbv beta iota zeta delta[M.pure M.clock M.applyTimed M.beforeCheck M.advance M.beginStart
 M.beginCurrent M.idle M.lock M.heartbeatTime M.liveTime M.reportRead M.put M.flush M.unlock M.wait M.endTime
 M.withTimed M.withLive M.withCounter M.setGate option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;
 try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:unfold Aligned in*;cbn[M.waited M.timed T.tasks T.withTasks B.gathered W.groups W.add];try exact Align.
 all:first[
   match goal with H:T.step ?c ?f ?ps ?a ?before=Some ?after|-_=>
     rewrite(timed_step c f ps a before after ltac:(discriminate)H);exact Align end|
   match goal with H:B.wait ?task=Some ?next,At:nth_error(Q.workers(B.pool ?task))(B.joined ?task)=Some ?worker|-_=>
     rewrite(waited task worker next At H);f_equal;exact Align end].
Qed.
Theorem initial stride workers n:Aligned(M.initial stride workers n).
Proof. reflexivity. Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->Aligned s->Aligned out.
Proof. intro Run;induction Run;intro Align;[exact Align|apply IHRun;eapply step;[exact Align|exact H]]. Qed.
End SourcePoolMonitoredRows.
Print Assumptions SourcePoolMonitoredRows.runs.
