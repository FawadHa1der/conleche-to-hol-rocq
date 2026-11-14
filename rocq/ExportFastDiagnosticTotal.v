(** Every actual Fast-driver failure has a concrete source diagnostic;
    the driver's progress literal is distinct from scanner-tag diagnostics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes ExportC ExportLocated ExportFastDriver
 ExportReconstructionErrors ExportDiagnosticRender ExportFastDiagnostic ExportFastInvariant.
Unset Implicit Arguments.
Module ExportFastDiagnosticTotal.
Local Opaque ExportLocated.addressSpace.
Lemma reconstruction:forall number reason,ExportReconstructionErrors.Allowed reason->
 exists d,ExportFastDiagnostic.render(ExportLocated.Located number None reason)=Some d.
Proof.
 intros number[reason|reason|reason|tag rest]Allowed;cbn[ExportReconstructionErrors.Allowed]in Allowed;try contradiction.
 - destruct reason;try contradiction;eexists;reflexivity.
 - eexists;reflexivity.
 - eexists;reflexivity.
Qed.
Theorem rendered:forall reason,ExportFastInvariant.Allowed reason->
 exists d,ExportFastDiagnostic.render reason=Some d.
Proof.
 intros reason Allowed;destruct Allowed.
 - eexists;apply ExportFastDiagnostic.scan_error.
 - apply reconstruction;assumption.
 - eexists;apply ExportFastDiagnostic.progress.
 - eexists;reflexivity.
Qed.
Theorem failure_message:forall input reason,Forall(fun c=>c<256)(concatBytes input)->
 ExportFastDriver.parseChunks input=inl reason->exists d,
 ExportFastDiagnostic.render reason=Some d/\
 ExportDiagnosticRender.class d=ExportLocated.classification reason/\
 ExportDiagnosticRender.line d=ExportLocated.position reason.
Proof.
 intros input reason Bytes Run;destruct(rendered reason(ExportFastInvariant.failure input reason Bytes Run))as[d Render].
 exists d;split;[exact Render|split].
 - eapply ExportFastDiagnostic.classification;exact Render.
 - eapply ExportFastDiagnostic.line_number;exact Render.
Qed.
Theorem invalid_string_unreachable:forall input number column,Forall(fun c=>c<256)(concatBytes input)->
 ExportFastDriver.parseChunks input<>
 inl(ExportLocated.Located number column(ExportC.ParseFailure ExportC.InvalidStringLiteral)).
Proof.
 intros input number column Bytes Run;apply(ExportFastInvariant.no_invalid_string number column).
 eapply ExportFastInvariant.failure;[exact Bytes|exact Run].
Qed.
End ExportFastDiagnosticTotal.
Print Assumptions ExportFastDiagnosticTotal.failure_message.
Print Assumptions ExportFastDiagnosticTotal.invalid_string_unreachable.
