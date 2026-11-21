(** Ordered successful task replies are reconstructed from the completed
    concrete workers. Their accumulated rows, statistics and public verdict
    agree with the instrumented pool's actual completion. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedCounts SourcePoolTimedInvariant SourcePoolTimedProjection
 SourcePoolWaitResults SourcePoolWaitIO SourceStats SourceDriverDiagnostic SourceDiagnosticPoolTasks
 SourceDiagnosticPoolTaskInvariant SourceDiagnosticPoolTaskCollected SourceDiagnosticPoolReferenceCollected
 SourceDiagnosticPoolReferenceWorkerFrames SourceDiagnosticPoolReferences SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedResults.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolTimedCounts.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module W:=SourcePoolWaitResults.
Definition payloads s:=combine(map Q.rows(Q.workers(B.pool(T.tasks s))))(map T.stats(T.locals s)).
Definition joined s:=W.gather(map(@inr SourceIOEffects.Text (W.Rows*SourceStats.WStats))(payloads s))W.initial.
Lemma zip_parts xs ys:Forall2 C.Count xs ys->
 map fst(combine(map Q.rows xs)(map T.stats ys))=map Q.rows xs /\
 map snd(combine(map Q.rows xs)(map T.stats ys))=map T.stats ys.
Proof. intro All;induction All;[split;reflexivity|destruct IHAll;cbn[map combine fst snd];split;f_equal;assumption]. Qed.
Theorem join_fields s:C.Balanced s->
 W.groups(joined s)=Q.groups(B.pool(T.tasks s)) /\
 W.stats(joined s)=map T.stats(T.locals s) /\ W.failure(joined s)=None.
Proof.
 intro All;destruct(zip_parts _ _ All)as[Rows Stats].
 unfold joined;rewrite W.normal;cbn[W.groups W.stats W.failure];unfold payloads.
 split;[unfold Q.groups;apply f_equal;exact Rows|split;[exact Stats|reflexivity]].
Qed.
Theorem reference_size core fe pcs s out:Q.Runs core fe pcs s out->length(Q.workers out)=length(Q.workers s).
Proof.
 intro Run;induction Run;[reflexivity|rewrite IHRun;exact(SourceDiagnosticPoolReferenceWorkerFrames.size _ _ _ _ _ _ H)].
Qed.
Lemma pair_size A B(Rel:A->B->Prop)xs ys:Forall2 Rel xs ys->length ys=length xs.
Proof. intro All;induction All;cbn[length];congruence. Qed.
Lemma balanced_size s:C.Balanced s->length(T.locals s)=length(Q.workers(B.pool(T.tasks s))).
Proof. intro All;exact(pair_size _ _ _ _ _ All). Qed.
Theorem completed core fe pcs count events out rep result:
 T.Runs core fe pcs(T.initial count(length pcs))events out->T.finish pcs out=Some(rep,result)->
 W.failure(joined out)=None /\ SourcePoolWaitIO.verdict pcs(joined out)=SourceDriverDiagnostic.fromCheck result /\
 exists tStart tEnd,T.phase out=T.Ended tStart tEnd /\
 SourcePoolWaitIO.report count tStart tEnd(joined out)=rep.
Proof.
 intros Run Finished;pose proof(SourcePoolTimedInvariant.initial_runs _ _ _ _ _ _ Run)as Balanced.
 destruct(join_fields out Balanced)as[Rows[Stats Failure]].
 pose proof(SourcePoolTimedProjection.runs_projection _ _ _ _ _ _ Run)as BaseRun.
 pose proof(SourceDiagnosticPoolTaskInvariant.runs _ _ _ _ _ BaseRun
   (SourceDiagnosticPoolTaskInvariant.initial count(length pcs)))as Good.
 pose proof(SourcePoolTimedProjection.finish_result pcs out rep result Finished)as BaseFinished.
 destruct(SourceDiagnosticPoolTaskCollected.completed _ _ _ Good BaseFinished)as[Done[Gather Collected]].
 assert(Count:length(T.locals out)=count).
 {rewrite(balanced_size out Balanced).
  pose proof(reference_size _ _ _ _ _(SourceDiagnosticPoolTaskCollected.runs_pool _ _ _ _ _ BaseRun))as Size.
  rewrite Size;cbn[T.initial T.tasks B.initial B.pool Q.initial Q.workers];apply repeat_length. }
 split;[exact Failure|split].
 - unfold SourcePoolWaitIO.verdict;rewrite Failure,Rows.
   change(SourceDriverDiagnostic.fromCheck(SourceDiagnosticPoolReferenceCollected.collect pcs(B.pool(T.tasks out)))=
     SourceDriverDiagnostic.fromCheck result);rewrite Collected;reflexivity.
 - unfold T.finish in Finished;destruct(T.phase out)as[|tStart|tStart tEnd]eqn:Phase;try discriminate.
   rewrite BaseFinished in Finished;inversion Finished;subst rep.
   exists tStart,tEnd;split;[reflexivity|].
   unfold SourcePoolWaitIO.report;rewrite Stats,Count;reflexivity.
Qed.
End SourcePoolTimedResults.
Print Assumptions SourcePoolTimedResults.completed.
