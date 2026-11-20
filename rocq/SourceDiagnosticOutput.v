(** The complete checkMain checker-error line uses the stored failure's
    fold position and the already-prepared declarations. It performs no
    second checker run and keeps the mode and integer elapsed time. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax ScanTypes SourceCheckError SourcePendingError SourceDiagnosticFailure
 SourceDriverText SourceAcceptedOutput.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticOutput.
Module F:=SourceDiagnosticFailure.
Definition stderr mode ds error now started:=ScanTypes.bytes("con-leche: "%string)++
 SourceCheckError.render(F.source error)++SourceDriverText.location ds(F.position error)++
 ScanTypes.bytes(" ("%string)++SourceAcceptedOutput.modeTag mode++ScanTypes.bytes(") t="%string)++
 SourceDriverText.msSecs(now-started)++ScanTypes.bytes("s"%string)++[10].
Definition output mode ds error now started:=(stderr mode ds error now started,SourceCheckError.exitCode(F.source error)).
Theorem error_code mode ds error now started:
 snd(output mode ds error now started)=SourcePendingError.code(F.erase error).
Proof. apply F.exit_code. Qed.
Theorem no_success mode ds error now started:snd(output mode ds error now started)<>0.
Proof. rewrite error_code;apply SourcePendingError.nonzero. Qed.
Theorem current_record(ds:list Declaration)error d:nth_error ds(F.position error)=Some d->In d ds.
Proof. apply nth_error_In. Qed.
End SourceDiagnosticOutput.
Print Assumptions SourceDiagnosticOutput.error_code.
Print Assumptions SourceDiagnosticOutput.no_success.
