(** Every normally completed interleaving of separate check, minimum update,
    and local append operations yields the exact serial check result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import CachedPoolInterleaving CachedPoolInterleavingValid
 CachedPoolInterleavingRefinement CachedPoolSchedule CachedPoolScheduleReplay
 CachedPoolScheduleCollected CachedPoolExecution CachedPoolResults CachedPending.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleavingCollected.
Import CachedPoolInterleaving.
Lemma completed_workers ts:forallb done ts=true->
 forallb CachedPoolSchedule.done(map projectWorker ts)=true /\
 map CachedPoolSchedule.rows(map projectWorker ts)=map rows ts.
Proof.
 induction ts as[|[fuel stage history result]ts IH];intro Finished;[split;reflexivity|].
 cbn[forallb]in Finished;apply andb_true_iff in Finished;destruct Finished as[Head Tail].
 unfold done in Head;cbn[phase]in Head;destruct stage;try discriminate.
 destruct(IH Tail)as[Done Rows];cbn[map forallb projectWorker phase remaining claims rows CachedPoolSchedule.done
 CachedPoolSchedule.phase CachedPoolSchedule.rows];rewrite Done,Rows;split;reflexivity.
Qed.
Lemma completed s:finished s=true->CachedPoolSchedule.finished(project s)=true /\
 CachedPoolSchedule.groups(project s)=groups s.
Proof.
 intro Finished;destruct(completed_workers(workers s)Finished)as[Done Rows].
 split;[exact Done|].
 unfold CachedPoolSchedule.groups,groups,project;cbn[CachedPoolSchedule.workers];rewrite Rows;reflexivity.
Qed.
Definition collect pcs s:=CachedPending.collect pcs
 (CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))(groups s))0.
Theorem exact mode fe pcs count out:0<count->
 Runs mode fe pcs(initial count(length pcs))out->finished out=true->
 collect pcs out=CachedPending.walk mode fe pcs.
Proof.
 intros Nonempty Trace Finished.
 pose proof(CachedPoolInterleavingRefinement.runs mode fe pcs _ out Trace
   (CachedPoolInterleavingValid.initial_valid mode fe pcs count))as Coarse.
 rewrite project_initial in Coarse.
 destruct(completed out Finished)as[Done Rows].
 pose proof(CachedPoolScheduleCollected.collected mode fe pcs count Nonempty(project out)Coarse Done)as Result.
 unfold CachedPoolExecution.run in Result.
 rewrite(CachedPoolScheduleReplay.finished_gather mode fe pcs count(project out)Coarse Done),Rows in Result.
 injection Result;trivial.
Qed.
End CachedPoolInterleavingCollected.
Print Assumptions CachedPoolInterleavingCollected.exact.
