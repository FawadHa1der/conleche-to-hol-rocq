(** The clock/statistics instrumentation retains exactly the actual worker
    task execution. A completed observed schedule therefore has the same
    rich checker result as the serial fold. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolTimedTasks SourceDiagnosticPoolTasks SourceDiagnosticFullPool
 SourceDiagnosticExecutable SourceDiagnosticCheckFold.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedProjection.
Import SourcePoolTimedTasks.
Lemma before_frame w now s out:beforeClock w now s=Some out->tasks out=tasks s.
Proof.
 unfold beforeClock;intro Run.
 repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn in Run end;
 try discriminate;inversion Run;reflexivity.
Qed.
Lemma after_frame w now s out:afterClock w now s=Some out->tasks out=tasks s.
Proof.
 unfold afterClock;intro Run.
 repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn in Run end;
 try discriminate;inversion Run;reflexivity.
Qed.
Lemma advance_projection core fe pcs w s out:advance core fe pcs w s=Some out->
 T.advance core fe pcs w(tasks s)=Some(tasks out).
Proof.
 unfold advance;intro Run.
 destruct(nth_error(R.workers(T.pool(tasks s)))w)as[t|];[|discriminate].
 destruct(nth_error(locals s)w)as[worker|];[|discriminate].
 destruct(allowed(R.control t)(timing worker));[|discriminate].
 destruct(T.advance core fe pcs w(tasks s))as[next|]eqn:Next;[|discriminate].
 inversion Run;subst;reflexivity.
Qed.
Lemma step_projection core fe pcs action s out:step core fe pcs action s=Some out->
 tasks out=tasks s \/ exists a,T.step core fe pcs a(tasks s)=Some(tasks out).
Proof.
 unfold step;destruct(phase s);destruct action;intro Run;try discriminate.
 - inversion Run;left;reflexivity.
 - destruct(T.spawn(tasks s))as[next|]eqn:Next;[|discriminate].
   inversion Run;subst;right;exists T.Spawn;exact Next.
 - destruct(T.wait(tasks s))as[next|]eqn:Next;[|discriminate].
   inversion Run;subst;right;exists T.Wait;exact Next.
 - right;exists(T.Advance w);apply advance_projection;exact Run.
 - left;eapply before_frame;exact Run.
 - left;eapply after_frame;exact Run.
 - destruct(T.finish pcs(tasks s));[|discriminate];destruct(forallb fresh(locals s));[|discriminate].
   inversion Run;left;reflexivity.
Qed.
Theorem runs_projection core fe pcs s events out:Runs core fe pcs s events out->
 T.Runs core fe pcs(tasks s)(tasks out).
Proof.
 intro Run;induction Run;[constructor|].
 destruct(step_projection core fe pcs action s mid H)as[Same|[a Step]].
 - rewrite Same in IHRun;exact IHRun.
 - eapply T.more;[exact Step|exact IHRun].
Qed.
Lemma finish_result pcs s rep result:finish pcs s=Some(rep,result)->T.finish pcs(tasks s)=Some result.
Proof.
 unfold finish;destruct(phase s);try discriminate.
 destruct(T.finish pcs(tasks s))as[value|]eqn:Done;[|discriminate].
 intro Run;inversion Run;subst;reflexivity.
Qed.
Theorem exact mode fe pcs count events out rep result:0<count->
 Runs(SourceDiagnosticExecutable.core mode)fe pcs(initial count(length pcs))events out->
 finish pcs out=Some(rep,result)->
 result=SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs.
Proof.
 intros Positive Run Finished.
 exact(SourceDiagnosticFullPool.exact mode fe pcs count(tasks out)result Positive
   (runs_projection _ _ _ _ _ _ Run)(finish_result pcs out rep result Finished)).
Qed.
End SourcePoolTimedProjection.
Print Assumptions SourcePoolTimedProjection.runs_projection.
Print Assumptions SourcePoolTimedProjection.exact.
