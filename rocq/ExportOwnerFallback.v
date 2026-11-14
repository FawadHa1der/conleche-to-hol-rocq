(** Actual serialChunks/serialRest fallback from the published reconstruction,
    preserving the source observable verdict and every chunk already read. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportFastDriver ExportStreamEquiv ExportSourceReached ExportSerialChunks ExportSerialTrace
 ExportRoundsGlobal ExportRoundsToTable ExportRoundsFallbackState.
Import ListNotations.
Unset Implicit Arguments.
Module ExportOwnerFallback.
Theorem serial_error width st carry n t buffers err:ExportSourceReached.Reached width st carry n t->
 ExportSerialChunks.run width st carry n t buffers=inl err->exists prefix,
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++buffers))=inl err.
Proof.
 intros[prefix Run]Failed;exists prefix;rewrite Run,<- (app_nil_r buffers),ExportSerialChunks.continuation,Failed;reflexivity.
Qed.
Theorem serial_rest width st carry n t buffers next tail m u reads result:ExportSourceReached.Reached width st carry n t->
 ExportSerialChunks.run width st carry n t buffers=inr(next,tail,m,u)->ExportSerialTrace.Runs width next tail m u reads result->
 exists prefix,ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++(buffers++ExportSerialTrace.input reads)))=ExportStreamEquiv.observe result.
Proof.
 intros[prefix Run]Prefix Rest;exists prefix;rewrite Run,(ExportSerialChunks.serial_rest width st carry n t buffers next tail m u reads result Prefix Rest);reflexivity.
Qed.
Definition state g:=ExportRoundsToTable.toState(ExportRoundsGlobal.prior g)(ExportRoundsGlobal.counters g)(ExportRoundsGlobal.declarations g).
Theorem fallback_error width g buffers pending err:ExportRoundsGlobal.GOK width g->
 ExportSerialChunks.run width(state g)[](ExportRoundsGlobal.lineNo g)(ExportRoundsGlobal.total g)(ExportSerialChunks.fallback buffers pending)=inl err->
 exists prefix,ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++ExportSerialChunks.fallback buffers pending))=inl err.
Proof.
 intros Global Run;apply serial_error with(st:=state g)(carry:=[])(n:=ExportRoundsGlobal.lineNo g)(t:=ExportRoundsGlobal.total g);[apply ExportRoundsFallbackState.reached;exact Global|exact Run].
Qed.
Theorem fallback_rest width g buffers pending next tail m u reads result:ExportRoundsGlobal.GOK width g->
 ExportSerialChunks.run width(state g)[](ExportRoundsGlobal.lineNo g)(ExportRoundsGlobal.total g)(ExportSerialChunks.fallback buffers pending)=inr(next,tail,m,u)->
 ExportSerialTrace.Runs width next tail m u reads result->exists prefix,
 ExportStreamEquiv.observe(ExportFastDriver.parseChunksAt width(prefix++(ExportSerialChunks.fallback buffers pending++ExportSerialTrace.input reads)))=ExportStreamEquiv.observe result.
Proof.
 intros Global Run Rest;apply serial_rest with(st:=state g)(carry:=[])(n:=ExportRoundsGlobal.lineNo g)(t:=ExportRoundsGlobal.total g)(next:=next)(tail:=tail)(m:=m)(u:=u);
 [apply ExportRoundsFallbackState.reached;exact Global|exact Run|exact Rest].
Qed.
End ExportOwnerFallback.
Print Assumptions ExportOwnerFallback.fallback_error.
Print Assumptions ExportOwnerFallback.fallback_rest.
