(** Complete immediate axiom queries return the actual local push list.
    Quot.sound keeps its bypass; ordinary header/type checking precedes
    standard/trust pins, sorryAx retention and nonstandard rejection. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceCanon BasisSyntax SourceAxiomPins SourceTrustStage CachedAxiomPins
 ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBasis SourceDiagnosticAxiom SourceDiagnosticAxiomText
 SourcePromiseState SourcePromiseCore SourcePromiseDeclarationValues SourcePromiseAxiomQueries SourcePromiseBranch
 SourcePromiseMappedState SourcePromiseLocalIndex.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseThinAxiom.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module DS:=SourceDiagnosticState.
Definition tail cv:S.CheckCM(list ConstantInfo):=
 SourcePromiseBranch.choose(SourcePromiseAxiomQueries.standard cv)(S.ret[CIAxiom cv])
 (if Name_eqb(cv_name cv)SourceTrustStage.trustCompilerName then
 SourcePromiseBranch.choose(SourcePromiseAxiomQueries.trustCompiler cv)(S.ret[CIAxiom cv])
 (S.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiom.named("unsupported Lean.trustCompiler shape ("%string)(cv_name cv))))else
 if Name_eqb(cv_name cv)SourceTrustStage.ofReduceNatName||Name_eqb(cv_name cv)SourceTrustStage.ofReduceBoolName then
 SourcePromiseBranch.choose(SourcePromiseAxiomQueries.ofReduce cv)(S.ret[CIAxiom cv])
 (S.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiom.named("unsupported compiler-trust axiom environment ("%string)(cv_name cv))))else
 if Name_eqb(cv_name cv)SourceAxiomPins.propextName||Name_eqb(cv_name cv)SourceAxiomPins.choiceName then
 S.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiom.named("standard axiom shape mismatch ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)sorryAxName then S.ret[]else
 S.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiomText.nonstandard(cv_name cv)))).
Definition sound cv:S.CheckCM(list ConstantInfo):=if SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw then S.ret[]else
 S.lift(R.fail Unsupported FormerTelescope(ScanTypes.bytes("quotient soundness axiom mismatch"%string))).
Definition check r cv:=if Name_eqb(cv_name cv)quotSoundName then sound cv else
 S.bind(SourcePromiseDeclarationValues.constant r cv)(fun _=>tail cv).
Definition sourceTail fe cv:DS.CheckCM SourceIndex.Indexed:=
 if CachedAxiomPins.standard fe cv then DS.ret(SourceIndex.push fe(CIAxiom cv))else
 if Name_eqb(cv_name cv)SourceTrustStage.trustCompilerName then
 if CachedAxiomPins.trustCompiler fe cv then DS.ret(SourceIndex.push fe(CIAxiom cv))else
 DS.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiom.named("unsupported Lean.trustCompiler shape ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)SourceTrustStage.ofReduceNatName||Name_eqb(cv_name cv)SourceTrustStage.ofReduceBoolName then
 if CachedAxiomPins.ofReduce fe cv then DS.ret(SourceIndex.push fe(CIAxiom cv))else
 DS.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiom.named("unsupported compiler-trust axiom environment ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)SourceAxiomPins.propextName||Name_eqb(cv_name cv)SourceAxiomPins.choiceName then
 DS.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiom.named("standard axiom shape mismatch ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)sorryAxName then DS.ret fe else
 DS.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiomText.nonstandard(cv_name cv))).
Theorem source_tail fe cv cache:sourceTail fe cv cache=DS.lift(SourceDiagnosticAxiom.tail fe cv)cache.
Proof. unfold sourceTail,SourceDiagnosticAxiom.tail;repeat first[reflexivity|match goal with|-context[if ?test then _ else _]=>destruct test end]. Qed.
Theorem tail_helper fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(tail cv)(sourceTail fe cv).
Proof.
 unfold tail,sourceTail;apply M.branch;[apply SourcePromiseAxiomQueries.standard_exact|apply M.ret_same|].
 destruct(Name_eqb(cv_name cv)SourceTrustStage.trustCompilerName).
 - apply M.branch;[apply SourcePromiseAxiomQueries.trust_exact|apply M.ret_same|intro cache;reflexivity].
 - destruct(Name_eqb(cv_name cv)SourceTrustStage.ofReduceNatName||Name_eqb(cv_name cv)SourceTrustStage.ofReduceBoolName).
   + apply M.branch;[apply SourcePromiseAxiomQueries.of_reduce_exact|apply M.ret_same|intro cache;reflexivity].
   + destruct(Name_eqb(cv_name cv)SourceAxiomPins.propextName||Name_eqb(cv_name cv)SourceAxiomPins.choiceName);[intro cache;reflexivity|].
     destruct(Name_eqb(cv_name cv)sorryAxName);[apply M.ret_same|intro cache;reflexivity].
Qed.
Theorem tail_same fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(tail cv)(DS.lift(SourceDiagnosticAxiom.tail fe cv)).
Proof. intro cache;rewrite<-source_tail;apply tail_helper. Qed.
Theorem sound_same fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(sound cv)(SourceDiagnosticBasis.sound fe cv).
Proof. unfold sound,SourceDiagnosticBasis.sound;destruct(SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw);intro cache;reflexivity. Qed.
Theorem check_same fe r q cv:C.Related fe r q->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(check r cv)(SourceDiagnosticAxiom.check q fe cv).
Proof.
 intro Same;unfold check,SourceDiagnosticAxiom.check;destruct(Name_eqb(cv_name cv)quotSoundName);[apply sound_same|].
 apply M.bind_same;[apply SourcePromiseDeclarationValues.constant_same;exact Same|intro;apply tail_same].
Qed.
End SourcePromiseThinAxiom.
