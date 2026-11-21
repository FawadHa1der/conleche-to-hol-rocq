(** Acceptance of the actual rich parallel commit loop implies the
    actual rich serial installation. The predicted base's injectivity is
    derived from its concrete construction at the public endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedInstallDriver SourceDeferredBase SourceBaseBuilder SourcePredictionLookup
 SourceParallelCommitCorrect SourceRecordInstall SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticInstall
 SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticImmediateDriver SourceDiagnosticWorkerResult SourceDiagnosticParallelCommit.
Unset Implicit Arguments.
Module SourceDiagnosticParallelAccepted.
Module P:=SourceDiagnosticParallelCommit.
Module F:=SourceDiagnosticFailure.
Module D:=CachedInstallDriver.
Theorem fold_erase mode fuel pins ds p:
 F.eraseResult(SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds p)=
 D.install(SourceRecordInstall.immediate mode fuel pins)ds p.
Proof.
 rewrite SourceDiagnosticInstallFold.fold_erasure;apply SourceDiagnosticImmediateDriver.install_same.
 intros fe record state;exact(SourceDiagnosticComplete.step_refines mode fuel pins fe record state).
Qed.
Theorem accepted mode fuel pins ds hash B slots vis replies installed:SourceDeferredBase.BaseInj hash B->
 P.run mode fuel pins ds hash B slots vis replies=P.Verdict(inr installed)->
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds D.initial=inr installed.
Proof.
 intros Injective Run;pose proof(f_equal P.erase Run)as Erased.
 rewrite P.run_erase in Erased;cbn[P.erase F.eraseResult]in Erased.
 pose proof(SourceParallelCommitCorrect.run_result mode fuel pins(SourceDiagnosticResult.tag SourceDiagnosticWorkerResult.missing)
   ds hash B slots vis replies Injective(inr installed)Erased)as Serial.
 rewrite <-fold_erase in Serial;apply F.accepted;exact Serial.
Qed.
Theorem actual mode fuel pins ds hash parts slots vis replies installed:
 P.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)slots vis replies=P.Verdict(inr installed)->
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds D.initial=inr installed.
Proof.
 apply accepted;unfold SourcePredictionLookup.actual,SourcePredictionLookup.base;apply SourceBaseBuilder.direct_base_injective.
Qed.
End SourceDiagnosticParallelAccepted.
Print Assumptions SourceDiagnosticParallelAccepted.actual.
