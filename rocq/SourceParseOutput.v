(** Actual checkMain parser-error stdout/stderr policy. Parser declines and
    invalid data carry a mode tag; internal parse errors carry file:line.
    Every diagnostic is the checked Fast renderer's actual message. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax ScanTypes ScanDecimalRender ExportLocated ExportDiagnosticRender
 ExportFastDiagnostic SourceAcceptedOutput.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParseOutput.
Module D:=ExportDiagnosticRender.
Definition text:=ScanTypes.bytes.
Definition code category:=match category with ExportLocated.Internal=>3|ExportLocated.Invalid=>1|ExportLocated.Declined=>2 end.
Definition stderr file mode diagnostic:=
 text("con-leche: "%string)++
 (match D.class diagnostic with
 |ExportLocated.Declined=>text("declined: "%string)++D.message diagnostic++text(" ("%string)++SourceAcceptedOutput.modeTag mode++text(")"%string)
 |ExportLocated.Invalid=>text("invalid: "%string)++D.message diagnostic++text(" ("%string)++SourceAcceptedOutput.modeTag mode++text(")"%string)
 |ExportLocated.Internal=>file++text(":"%string)++ScanDecimalRender.digits(D.line diagnostic)++text(": "%string)++D.message diagnostic end)++[10].
Definition output file mode reason:=option_map(fun d=>(stderr file mode d,code(D.class d)))(ExportFastDiagnostic.render reason).
Theorem classification file mode reason bytes status:output file mode reason=Some(bytes,status)->
 status=code(ExportLocated.classification reason).
Proof.
 unfold output;destruct(ExportFastDiagnostic.render reason)as[d|]eqn:Render;[|discriminate].
 intro Run;inversion Run;subst;rewrite(ExportFastDiagnostic.classification reason d Render);reflexivity.
Qed.
Theorem nonzero category:code category<>0.
Proof. destruct category;discriminate. Qed.
Theorem code_range category:code category<4.
Proof. destruct category;repeat constructor. Qed.
End SourceParseOutput.
Print Assumptions SourceParseOutput.classification.
