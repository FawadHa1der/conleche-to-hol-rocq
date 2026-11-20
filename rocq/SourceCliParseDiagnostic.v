(** Concrete CLI parser diagnostics come from the same failed parse of the
    selected input. No diagnostic reparse or supplied error message is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportFastDriver ExportFastDiagnostic ExportFastDiagnosticTotal
 ExportDiagnosticRender SourceDriverReport SourceDriverReportFacts SourceCliReport SourceParseOutput.
Unset Implicit Arguments.
Module SourceCliParseDiagnostic.
Theorem failed argv hardware pins inputs missing hash file mode stride jobs mark reason:
 SourceCliReport.run argv hardware pins inputs missing hash=
 Some(SourceCliReport.Checked file mode stride jobs mark(SourceDriverReport.ParseFailed reason))->
 ExportFastDriver.parseChunks(inputs file)=inl reason.
Proof.
 intro Run;apply(SourceDriverReportFacts.parse_failed mode pins(inputs file)missing hash jobs reason).
 eapply SourceCliReport.selected;exact Run.
Qed.
Theorem output argv hardware pins inputs missing hash file mode stride jobs mark reason:
 Forall(fun c=>c<256)(concatBytes(inputs file))->
 SourceCliReport.run argv hardware pins inputs missing hash=
 Some(SourceCliReport.Checked file mode stride jobs mark(SourceDriverReport.ParseFailed reason))->
 exists diagnostic,ExportFastDiagnostic.render reason=Some diagnostic /\
 SourceParseOutput.output file mode reason=
 Some(SourceParseOutput.stderr file mode diagnostic,SourceParseOutput.code(ExportDiagnosticRender.class diagnostic)).
Proof.
 intros Bytes Run;pose proof(failed argv hardware pins inputs missing hash file mode stride jobs mark reason Run)as Parse.
 destruct(ExportFastDiagnosticTotal.failure_message(inputs file)reason Bytes Parse)as[d[Render _]].
 exists d;split;[exact Render|unfold SourceParseOutput.output;rewrite Render;reflexivity].
Qed.
End SourceCliParseDiagnostic.
Print Assumptions SourceCliParseDiagnostic.output.
