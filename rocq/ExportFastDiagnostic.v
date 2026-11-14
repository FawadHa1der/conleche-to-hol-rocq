(** The driver's progress guard has its own source literal, distinct from the
    scanner's noProgress tag. All ordinary source errors use the checked renderer. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import ScanTypes ExportC ExportLocated ExportFastDriver ExportDiagnosticRender ScanErrorRender.
Unset Implicit Arguments.
Module ExportFastDiagnostic.
Definition render(e:ExportLocated.Failure):option ExportDiagnosticRender.Diagnostic:=
 match e with
 |ExportLocated.Located n None(ExportC.ScanFailure ScanTypes.noProgress _)=>
   Some(ExportDiagnosticRender.mkDiagnostic ExportLocated.Internal
     (ScanTypes.bytes("the line scanner made no progress"%string))n)
 |_=>ExportDiagnosticRender.render e end.
Theorem progress:forall n tail,
 render(ExportLocated.Located n None(ExportC.ScanFailure ScanTypes.noProgress tail))=
 Some(ExportDiagnosticRender.mkDiagnostic ExportLocated.Internal
   (ScanTypes.bytes("the line scanner made no progress"%string))n).
Proof. reflexivity. Qed.
Theorem scan_error:forall b i n tag position,
 render(ExportFastDriver.scanError b i n tag position)=
 Some(ExportDiagnosticRender.mkDiagnostic ExportLocated.Internal(ScanErrorRender.render tag(position-i))n).
Proof. intros;unfold ExportFastDriver.scanError,render,ExportDiagnosticRender.render;destruct tag;reflexivity. Qed.
Theorem classification:forall e d,render e=Some d->ExportDiagnosticRender.class d=ExportLocated.classification e.
Proof.
 intros e d;destruct e as[n col reason|].
 - destruct reason as[p|p|p|tag tail].
   + destruct col;exact(ExportDiagnosticRender.classification _ _).
   + destruct col;exact(ExportDiagnosticRender.classification _ _).
   + destruct col;exact(ExportDiagnosticRender.classification _ _).
   + destruct col as[position|];[exact(ExportDiagnosticRender.classification _ _)|].
     destruct tag;cbn[render ExportDiagnosticRender.render];intro equal;try discriminate;inversion equal;reflexivity.
 - exact(ExportDiagnosticRender.classification _ _).
Qed.
Theorem line_number:forall e d,render e=Some d->ExportDiagnosticRender.line d=ExportLocated.position e.
Proof.
 intros e d;destruct e as[n col reason|].
 - destruct reason as[p|p|p|tag tail].
   + destruct col;exact(ExportDiagnosticRender.line_number _ _).
   + destruct col;exact(ExportDiagnosticRender.line_number _ _).
   + destruct col;exact(ExportDiagnosticRender.line_number _ _).
   + destruct col as[position|];[exact(ExportDiagnosticRender.line_number _ _)|].
     destruct tag;cbn[render ExportDiagnosticRender.render];intro equal;try discriminate;inversion equal;reflexivity.
 - exact(ExportDiagnosticRender.line_number _ _).
Qed.
End ExportFastDiagnostic.
Print Assumptions ExportFastDiagnostic.classification.
