(** A completed source reference execution collects the exact rich serial
    result. Reference protocol steps and message preservation are both
    derived from the worker's actual execution, not observation oracles. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CachedPending CachedExecutable CachedPoolResults SourceDiagnosticCore
 SourceDiagnosticFailure SourceDiagnosticCheckFold SourceDiagnosticPoolResults SourceDiagnosticPoolInterleaving
 SourceDiagnosticPoolCollected SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceFrames SourceDiagnosticPoolReferenceRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceCollected.
Import SourceDiagnosticPoolReferences.
Module F:=SourceDiagnosticFailure.
Lemma done_project t:P.done(projectWorker t)=done t.
Proof. destruct t as[fuel stage history result];destruct stage as[p| |k|k obs r];[destruct p| | |];reflexivity. Qed.
Lemma finished_workers ts:forallb P.done(map projectWorker ts)=forallb done ts.
Proof. induction ts;[reflexivity|cbn[map forallb];rewrite done_project,IHts;reflexivity]. Qed.
Lemma finished_project s:P.finished(project s)=finished s.
Proof. unfold P.finished,finished,project;cbn[P.workers];apply finished_workers. Qed.
Lemma groups_project s:P.groups(project s)=groups s.
Proof. unfold P.groups,groups,project;cbn[P.workers];rewrite map_map;reflexivity. Qed.
Definition collect pcs s:=SourceDiagnosticPoolResults.collect pcs
 (CachedPoolResults.merge(F.Result nat)(repeat None(length pcs))(groups s))0.
Theorem exact mode core fe pcs count out:
 (forall view,SourceDiagnosticCore.Related(core view)(CachedExecutable.core mode view))->
 0<count->Runs core fe pcs(initial count(length pcs))out->finished out=true->
 collect pcs out=SourceDiagnosticCheckFold.walk core fe pcs.
Proof.
 intros Related Nonempty Trace Finished.
 pose proof(SourceDiagnosticPoolReferenceRefinement.runs core fe pcs _ out Trace
   (SourceDiagnosticPoolReferenceFrames.initial_good count(length pcs)))as Coarse.
 rewrite project_initial in Coarse.
 pose proof(SourceDiagnosticPoolCollected.exact mode core Related fe pcs count(project out)Nonempty Coarse
   ltac:(rewrite finished_project;exact Finished))as Result.
 unfold SourceDiagnosticPoolCollected.collect,SourceDiagnosticPoolCollected.table in Result.
 rewrite groups_project in Result;exact Result.
Qed.
End SourceDiagnosticPoolReferenceCollected.
Print Assumptions SourceDiagnosticPoolReferenceCollected.exact.
