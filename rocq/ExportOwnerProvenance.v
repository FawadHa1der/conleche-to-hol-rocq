(** Parser reachability indexed by the exact completed byte chunks, rather
    than an existential input witness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportFastDriver ExportStreamEquiv ExportRoundsPages ExportRoundsHolds ExportRoundsGlobal
 ExportRoundsFallbackState ExportOwnerFallback ExportOwnerBegin ExportOwnerCommit ExportOwnerCommitExecution.
Import ListNotations ExportRoundsGlobal.
Unset Implicit Arguments.
Module ExportOwnerProvenance.
Definition Reached width prefix g:=forall rest,
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++rest))=
 ExportStreamEquiv.observe(ExportFastDriver.chunks width(ExportOwnerFallback.state g)[](lineNo g)(total g)rest).
Theorem initial width:Reached width[]initial.
Proof.
 intro rest;apply ExportStreamEquiv.parse.
 apply ExportRoundsFallbackState.equiv with(T:=ExportRoundsPages.tabs(prior initial))(c:=counters initial).
 - constructor;intros[|j];reflexivity.
 - apply ExportRoundsFallbackState.held;exact ExportRoundsGlobal.initial_prior.
 - reflexivity.
Qed.
Theorem step defaults width prefix g bs vs W nr replies next:Reached width prefix g->GOK width g->
 ExportOwnerBegin.Runs defaults width(prior g)(counters g)bs(Some(vs,W,nr))->
 ExportOwnerCommit.run defaults width g bs vs W replies=Some next->Reached width(prefix++bs)next.
Proof.
 intros Prefix Global Begin Commit rest;rewrite<-app_assoc,Prefix.
 exact(ExportOwnerCommitExecution.continuation defaults width g bs vs W nr replies next Global Begin Commit rest).
Qed.
Theorem finish width prefix g:Reached width prefix g->
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width prefix)=inr(declarations g).
Proof. intro Prefix;specialize(Prefix[]);rewrite app_nil_r in Prefix;exact Prefix. Qed.
End ExportOwnerProvenance.
Print Assumptions ExportOwnerProvenance.step.
Print Assumptions ExportOwnerProvenance.finish.
