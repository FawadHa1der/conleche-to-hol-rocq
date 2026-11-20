(** Normal computed driver reports always exist. A speculative prediction
    failure is unreachable after the actual constructed source execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend CoreKnot ExportFastDriver SourceFastFrontend
 SourceDriverReport SourceDriverPhases SourceConstructedPool CachedInstallDriver SourceRecordInstall
 SourceParallelPool SourcePreparation SourcePreludeParse.
Unset Implicit Arguments.
Module SourceDriverReportFacts.
Local Opaque ExportFastDriver.parseChunks CoreKnot.checkFuel SourcePreludeParse.declarations.
Definition Ordinary report:=match report with
 |SourceDriverReport.Checked _(inl(SourceParallelPool.PredictionFailure _ _ _))=>False|_=>True end.
Theorem complete mode pins chunks missing hash jobs:
 exists report,SourceDriverReport.run mode pins chunks missing hash jobs=Some report /\ Ordinary report.
Proof.
 unfold SourceDriverReport.run;destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks))as[reason|ds].
 - eexists;split;[reflexivity|exact I].
 - rewrite SourceDriverPhases.exact;unfold SourceConstructedPool.checkResult.
   destruct(CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode CoreKnot.checkFuel pins)mode
    (SourcePreparation.prepare SourcePreludeParse.declarations ds));eexists;split;[reflexivity|exact I|reflexivity|exact I].
Qed.
Theorem ordinary mode pins chunks missing hash jobs report:
 SourceDriverReport.run mode pins chunks missing hash jobs=Some report->Ordinary report.
Proof. intro Run;destruct(complete mode pins chunks missing hash jobs)as[r[Computed Good]];rewrite Run in Computed;inversion Computed;subst;exact Good. Qed.
Theorem parse_failed mode pins chunks missing hash jobs reason:
 SourceDriverReport.run mode pins chunks missing hash jobs=Some(SourceDriverReport.ParseFailed reason)->
 ExportFastDriver.parseChunks chunks=inl reason.
Proof.
 unfold SourceDriverReport.run;destruct(ExportFastDriver.parseChunks chunks)as[error|st]eqn:Parsed.
 - intro Run;inversion Run;reflexivity.
 - cbn[SourceFastFrontend.declarationsOf];rewrite SourceDriverPhases.exact;discriminate.
Qed.
End SourceDriverReportFacts.
Print Assumptions SourceDriverReportFacts.complete.
Print Assumptions SourceDriverReportFacts.parse_failed.
