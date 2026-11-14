(** Source Reached observes ParseResultD declarations. The earlier stronger
    state-valued invariant implies this one; this exact source observation also
    permits changing the finite-map representation for serial fallback. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportFastDriver ExportStreamReached ExportStateEquiv ExportStreamEquiv.
Import ListNotations.
Unset Implicit Arguments.
Module ExportSourceReached.
Definition Reached width st carry number total:Prop:=exists done,forall rest,
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(done++rest))=
 ExportStreamEquiv.observe(ExportFastDriver.chunks width st carry number total rest).
Theorem stronger width st carry n t:ExportStreamReached.Reached width st carry n t->Reached width st carry n t.
Proof. intros[done Run];exists done;intro rest;rewrite Run;reflexivity. Qed.
Theorem equiv width a b carry n t:Reached width a carry n t->ExportStateEquiv.Equiv a b->Reached width b carry n t.
Proof. intros[done Run]Eq;exists done;intro rest;rewrite Run;apply ExportStreamEquiv.parse;exact Eq. Qed.
Theorem step width st carry n t bytes next tail m u:Reached width st carry n t->
 ExportFastDriver.chunkStep width st carry n t bytes=inr(next,tail,m,u)->Reached width next tail m u.
Proof.
 intros[done Run]Step;exists(done++[bytes]);intro rest;rewrite<-app_assoc;cbn[app];rewrite Run;cbn[ExportFastDriver.chunks];rewrite Step;reflexivity.
Qed.
Theorem error width st carry n t bytes err:Reached width st carry n t->
 ExportFastDriver.chunkStep width st carry n t bytes=inl err->
 exists reads,ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width reads)=inl err.
Proof.
 intros[done Run]Step;exists(done++[bytes]);rewrite Run;cbn[ExportFastDriver.chunks];rewrite Step;reflexivity.
Qed.
Theorem finish width st carry n t:Reached width st carry n t->exists reads,
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width reads)=ExportStreamEquiv.observe(ExportFastDriver.chunkFinish width st carry n).
Proof. intros[done Run];exists done;specialize(Run[]);rewrite app_nil_r in Run;exact Run. Qed.
End ExportSourceReached.
Print Assumptions ExportSourceReached.equiv.
Print Assumptions ExportSourceReached.finish.
