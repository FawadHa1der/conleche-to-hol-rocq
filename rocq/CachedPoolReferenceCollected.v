(** A normally completed pool with explicit reference calls returns the
    serial checker's exact success or first failure. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import CachedPoolReferences CachedPoolReferenceFrames CachedPoolReferenceRefinement
 CachedPoolInterleaving CachedPoolInterleavingCollected CachedPending CachedPoolResults.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolReferenceCollected.
Import CachedPoolReferences.
Lemma done_project t:P.done(projectWorker t)=done t.
Proof. destruct t as[fuel stage history result];destruct stage as[p| |k|k obs r];[destruct p| | |];reflexivity. Qed.
Lemma finished_workers ts:forallb P.done(map projectWorker ts)=forallb done ts.
Proof. induction ts;[reflexivity|cbn[map forallb];rewrite done_project,IHts;reflexivity]. Qed.
Lemma finished_project s:P.finished(project s)=finished s.
Proof. unfold P.finished,finished,project;cbn[P.workers];apply finished_workers. Qed.
Lemma groups_project s:P.groups(project s)=groups s.
Proof. unfold P.groups,groups,project;cbn[P.workers];rewrite map_map;reflexivity. Qed.
Definition collect pcs s:=CachedPending.collect pcs
 (CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))(groups s))0.
Theorem exact mode fe pcs count out:0<count->Runs mode fe pcs(initial count(length pcs))out->
 finished out=true->collect pcs out=CachedPending.walk mode fe pcs.
Proof.
 intros Nonempty Trace Finished.
 pose proof(CachedPoolReferenceRefinement.runs mode fe pcs _ out Trace
   (CachedPoolReferenceFrames.initial_good count(length pcs)))as Coarse.
 rewrite project_initial in Coarse.
 pose proof(CachedPoolInterleavingCollected.exact mode fe pcs count(project out)Nonempty Coarse
   ltac:(rewrite finished_project;exact Finished))as Result.
 unfold CachedPoolInterleavingCollected.collect in Result;rewrite groups_project in Result;exact Result.
Qed.
End CachedPoolReferenceCollected.
Print Assumptions CachedPoolReferenceCollected.exact.
