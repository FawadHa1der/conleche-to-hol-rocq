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
Module SourcePromiseAxiom.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module G:=SourcePromiseAxiomQueries.
Module B:=SourcePromiseBranch.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module D:=SourceDiagnosticAxiom.
Module DS:=SourceDiagnosticState.
Module A:=SourceAxiomPins.
Module T:=SourceTrustStage.
Definition tail cv:S.CheckCM(list ConstantInfo):=
 B.choose(G.standard cv)(S.ret[CIAxiom cv])
 (if Name_eqb(cv_name cv)T.trustCompilerName then
 B.choose(G.trustCompiler cv)(S.ret[CIAxiom cv])
 (S.lift(R.fail Unsupported CoreReductionUnsupported(D.named("unsupported Lean.trustCompiler shape ("%string)(cv_name cv))))else
 if Name_eqb(cv_name cv)T.ofReduceNatName||Name_eqb(cv_name cv)T.ofReduceBoolName then
 B.choose(G.ofReduce cv)(S.ret[CIAxiom cv])
 (S.lift(R.fail Unsupported CoreReductionUnsupported(D.named("unsupported compiler-trust axiom environment ("%string)(cv_name cv))))else
 if Name_eqb(cv_name cv)A.propextName||Name_eqb(cv_name cv)A.choiceName then
 S.lift(R.fail Unsupported CoreReductionUnsupported(D.named("standard axiom shape mismatch ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)sorryAxName then S.ret[]else
 S.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiomText.nonstandard(cv_name cv)))).
Definition sound cv:S.CheckCM(list ConstantInfo):=if SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw then S.ret[]else
 S.lift(R.fail Unsupported FormerTelescope(ScanTypes.bytes("quotient soundness axiom mismatch"%string))).
Definition check r cv:=if Name_eqb(cv_name cv)quotSoundName then sound cv else
 S.bind(SourcePromiseDeclarationValues.constant r cv)(fun _=>tail cv).
Definition sourceTail fe cv:DS.CheckCM SourceIndex.Indexed:=
 if CachedAxiomPins.standard fe cv then DS.ret(SourceIndex.push fe(CIAxiom cv))else
 if Name_eqb(cv_name cv)T.trustCompilerName then
 if CachedAxiomPins.trustCompiler fe cv then DS.ret(SourceIndex.push fe(CIAxiom cv))else
 DS.lift(R.fail Unsupported CoreReductionUnsupported(D.named("unsupported Lean.trustCompiler shape ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)T.ofReduceNatName||Name_eqb(cv_name cv)T.ofReduceBoolName then
 if CachedAxiomPins.ofReduce fe cv then DS.ret(SourceIndex.push fe(CIAxiom cv))else
 DS.lift(R.fail Unsupported CoreReductionUnsupported(D.named("unsupported compiler-trust axiom environment ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)A.propextName||Name_eqb(cv_name cv)A.choiceName then
 DS.lift(R.fail Unsupported CoreReductionUnsupported(D.named("standard axiom shape mismatch ("%string)(cv_name cv)))else
 if Name_eqb(cv_name cv)sorryAxName then DS.ret fe else
 DS.lift(R.fail Unsupported CoreReductionUnsupported(SourceDiagnosticAxiomText.nonstandard(cv_name cv))).
Theorem source_tail fe cv cache:sourceTail fe cv cache=DS.lift(D.tail fe cv)cache.
Proof. unfold sourceTail,D.tail;repeat first[reflexivity|match goal with|-context[if ?test then _ else _]=>destruct test end]. Qed.
Theorem tail_helper fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(tail cv)(sourceTail fe cv).
Proof.
 unfold tail,sourceTail;apply M.branch;[apply G.standard_exact|apply M.ret_same|].
 destruct(Name_eqb(cv_name cv)T.trustCompilerName).
 - apply M.branch;[apply G.trust_exact|apply M.ret_same|intro cache;reflexivity].
 - destruct(Name_eqb(cv_name cv)T.ofReduceNatName||Name_eqb(cv_name cv)T.ofReduceBoolName).
   + apply M.branch;[apply G.of_reduce_exact|apply M.ret_same|intro cache;reflexivity].
   + destruct(Name_eqb(cv_name cv)A.propextName||Name_eqb(cv_name cv)A.choiceName);[intro cache;reflexivity|].
     destruct(Name_eqb(cv_name cv)sorryAxName);[apply M.ret_same|intro cache;reflexivity].
Qed.
Theorem tail_same fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(tail cv)(DS.lift(D.tail fe cv)).
Proof. intro cache;rewrite<-source_tail;apply tail_helper. Qed.
Theorem sound_same fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(sound cv)(SourceDiagnosticBasis.sound fe cv).
Proof. unfold sound,SourceDiagnosticBasis.sound;destruct(SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw);intro cache;reflexivity. Qed.
Theorem check_same fe r q cv:C.Related fe r q->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(check r cv)(D.check q fe cv).
Proof.
 intro Same;unfold check,D.check;destruct(Name_eqb(cv_name cv)quotSoundName);[apply sound_same|].
 apply M.bind_same;[apply SourcePromiseDeclarationValues.constant_same;exact Same|intro;apply tail_same].
Qed.
End SourcePromiseAxiom.
Print Assumptions SourcePromiseAxiom.check_same.
