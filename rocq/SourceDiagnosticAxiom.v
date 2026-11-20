(** Complete immediate axiom dispatch with full source messages. Quot.sound
    bypasses ordinary header checks; standard pins and compiler-trust
    checks precede sorryAx handling and nonstandard-axiom rejection. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceAxiomPins SourceTrustStage
 CachedAxiomPins CachedAxiomStage DisplayName ScanTypes
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticDeclarationValues
 SourceDiagnosticBasis SourceDiagnosticAxiomText SourceDiagnosticValues.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticAxiom.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module A:=SourceAxiomPins.
Module T:=SourceTrustStage.
Definition named prefix n:=ScanTypes.bytes prefix++DisplayName.render n++[41].
Definition tail fe cv:R.Result SourceIndex.Indexed:=
 if CachedAxiomPins.standard fe cv then R.ret(SourceIndex.push fe(CIAxiom cv))else
 if Name_eqb(cv_name cv)T.trustCompilerName then
 if CachedAxiomPins.trustCompiler fe cv then R.ret(SourceIndex.push fe(CIAxiom cv))else
 R.fail Unsupported CoreReductionUnsupported(named("unsupported Lean.trustCompiler shape ("%string)(cv_name cv))else
 if Name_eqb(cv_name cv)T.ofReduceNatName||Name_eqb(cv_name cv)T.ofReduceBoolName then
 if CachedAxiomPins.ofReduce fe cv then R.ret(SourceIndex.push fe(CIAxiom cv))else
 R.fail Unsupported CoreReductionUnsupported(named("unsupported compiler-trust axiom environment ("%string)(cv_name cv))else
 if Name_eqb(cv_name cv)A.propextName||Name_eqb(cv_name cv)A.choiceName then
 R.fail Unsupported CoreReductionUnsupported(named("standard axiom shape mismatch ("%string)(cv_name cv))else
 if Name_eqb(cv_name cv)sorryAxName then R.ret fe else
 R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiomText.nonstandard(cv_name cv)).
Definition check r fe cv:=if Name_eqb(cv_name cv)quotSoundName then SourceDiagnosticBasis.sound fe cv else
 S.bind(SourceDiagnosticDeclarationValues.constant r fe cv)(fun _=>S.lift(tail fe cv)).
Theorem tail_erasure fe cv:R.erase(tail fe cv)=CachedAxiomStage.tail fe cv.
Proof.
 unfold tail,CachedAxiomStage.tail;
 repeat first[reflexivity|match goal with |-context[if ?b then _ else _]=>destruct b end].
Qed.
Theorem check_refines r q fe cv:C.Related r q->S.Refines(check r fe cv)(CachedAxiomStage.check q fe cv).
Proof.
 intro Same;unfold check,CachedAxiomStage.check;destruct(Name_eqb(cv_name cv)quotSoundName);[apply SourceDiagnosticBasis.sound_refines|].
 apply S.bind_refines;[apply SourceDiagnosticDeclarationValues.constant_refines;exact Same|intro;apply SourceDiagnosticValues.lift_same;apply tail_erasure].
Qed.
End SourceDiagnosticAxiom.
Print Assumptions SourceDiagnosticAxiom.check_refines.
