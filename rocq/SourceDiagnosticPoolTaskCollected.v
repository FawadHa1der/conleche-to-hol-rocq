(** The actual ordered wait accumulator, rather than a supplied array of
    results, yields the exact serial checker verdict on normal completion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolTaskInvariant SourceDiagnosticPoolReferences
 SourceDiagnosticPoolReferenceCollected CachedPending CachedPoolResults SourceDiagnosticCore CachedExecutable SourceDiagnosticCheckFold.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTaskCollected.
Import SourceDiagnosticPoolTasks.
Lemma step_pool mode fe pcs action s out:step mode fe pcs action s=Some out->
 pool out=pool s \/ exists w,P.tick mode fe pcs w(pool s)=Some(pool out).
Proof.
 destruct action;cbn[step];intro Run.
 - unfold spawn in Run;destruct(waiting s);[discriminate|];destruct(spawned s<?length(P.workers(pool s)));
   inversion Run;subst out;left;reflexivity.
 - unfold wait in Run;destruct(waiting s);[|discriminate];destruct(nth_error(P.workers(pool s))(joined s))as[t|];[|discriminate].
   destruct(P.done t);[|discriminate];inversion Run;subst out;left;reflexivity.
 - unfold advance in Run;destruct(w<?spawned s);[|discriminate];destruct(P.tick mode fe pcs w(pool s))as[p|]eqn:Tick;[|discriminate].
   inversion Run;subst out;right;exists w;exact Tick.
Qed.
Theorem runs_pool mode fe pcs s out:Runs mode fe pcs s out->P.Runs mode fe pcs(pool s)(pool out).
Proof.
 intro Trace;induction Trace;[constructor|].
 destruct(step_pool mode fe pcs action s mid H)as[Same|[w Tick]].
 - rewrite Same in IHTrace;exact IHTrace.
 - eapply P.step;[exact Tick|exact IHTrace].
Qed.
Theorem completed pcs s result:Good s->finish pcs s=Some result->
 P.finished(pool s)=true /\ gathered s=P.groups(pool s) /\ SourceDiagnosticPoolReferenceCollected.collect pcs(pool s)=result.
Proof.
 intros[_[_[_[_[Done Gather]]]]]Run;unfold finish in Run.
 destruct(waiting s&&(joined s=?length(P.workers(pool s))))eqn:Finished;[|discriminate].
 apply andb_true_iff in Finished;destruct Finished as[Waiting Joined];apply Nat.eqb_eq in Joined.
 rewrite Joined,firstn_all in Gather;split.
 - unfold P.finished;apply forallb_forall;intros t Inside.
   apply In_nth_error in Inside;destruct Inside as[j At];eapply Done;[rewrite Joined;apply nth_error_Some;rewrite At;discriminate|exact At].
 - split;[exact Gather|].
   unfold SourceDiagnosticPoolReferenceCollected.collect,P.groups;rewrite <-Gather;injection Run;intro;assumption.
Qed.
Theorem exact mode core fe pcs count out result:
 (forall view,SourceDiagnosticCore.Related(core view)(CachedExecutable.core mode view))->
 0<count->Runs core fe pcs(initial count(length pcs))out->
 finish pcs out=Some result->result=SourceDiagnosticCheckFold.walk core fe pcs.
Proof.
 intros Related Positive Trace Finish.
 pose proof(SourceDiagnosticPoolTaskInvariant.runs core fe pcs _ _ Trace
   (SourceDiagnosticPoolTaskInvariant.initial count(length pcs)))as GoodOut.
 destruct(completed pcs out result GoodOut Finish)as[Finished[Gather Result]].
 rewrite <-Result;apply(SourceDiagnosticPoolReferenceCollected.exact mode core fe pcs count(pool out)
   Related Positive(runs_pool core fe pcs _ _ Trace)Finished).
Qed.
End SourceDiagnosticPoolTaskCollected.
Print Assumptions SourceDiagnosticPoolTaskCollected.exact.
