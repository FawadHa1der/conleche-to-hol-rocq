(** The two-phase source diagnostic driver with concrete immediate
    non-general-block arms. Correspondence is pointwise throughout: no
    functional extensionality or successful-check callback is needed. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreNative CoreKnot SourceTrustStage CachedState CachedInstallDriver CachedImmediate
 SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticState SourceDiagnosticInstall
 SourceDiagnosticDriver SourceDiagnosticImmediate.
Unset Implicit Arguments.
Module SourceDiagnosticImmediateDriver.
Module F:=SourceDiagnosticFailure.
Module I:=SourceDiagnosticImmediate.
Module D:=CachedInstallDriver.
Local Opaque CoreKnot.checkFuel.
Section Congruence.
Variables(a b:D.Immediate).
Hypothesis Same:forall fe d s,a fe d s=b fe d s.
Lemma keep_same fe pend d s:D.keep a fe pend d s=D.keep b fe pend d s.
Proof. unfold D.keep,CachedState.bindC;rewrite Same;reflexivity. Qed.
Lemma step_same i fe pend d s:D.step a i fe pend d s=D.step b i fe pend d s.
Proof.
 destruct d;cbn[D.step];try apply keep_same;try reflexivity.
 - destruct(Name_mem(cv_name val)CoreNative.natOpNames||Name_mem(cv_name val)CoreNative.natDivModNames);[apply keep_same|reflexivity].
 - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames);[apply keep_same|reflexivity].
Qed.
Lemma declaration_same p d:D.declStep a p d=D.declStep b p d.
Proof. unfold D.declStep;rewrite step_same;reflexivity. Qed.
Lemma install_same ds:forall p,D.install a ds p=D.install b ds p.
Proof.
 induction ds;intro p;[reflexivity|].
 cbn[D.install];rewrite declaration_same;destruct(D.declStep b p a0);[reflexivity|apply IHds].
Qed.
Lemma declarations_same mode ds:D.checkDecls a mode ds=D.checkDecls b mode ds.
Proof. unfold D.checkDecls;rewrite install_same;reflexivity. Qed.
End Congruence.
Definition checkDecls mode pins install:=SourceDiagnosticDriver.checkDecls mode(I.step mode CoreKnot.checkFuel pins install).
Theorem erasure mode pins install ds:F.eraseResult(checkDecls mode pins install ds)=
 CachedImmediate.declarations mode pins(I.eraseBlock install)ds.
Proof.
 unfold checkDecls;rewrite SourceDiagnosticDriver.check_erasure;unfold CachedImmediate.declarations.
 apply declarations_same;intros fe d s;apply I.step_refines.
Qed.
Theorem acceptance mode pins install ds env:checkDecls mode pins install ds=inr env<->
 CachedImmediate.declarations mode pins(I.eraseBlock install)ds=inr env.
Proof.
 rewrite <-erasure;unfold F.eraseResult;destruct(checkDecls mode pins install ds);split;intro Equal;try discriminate;inversion Equal;reflexivity.
Qed.
End SourceDiagnosticImmediateDriver.
Print Assumptions SourceDiagnosticImmediateDriver.erasure.
Print Assumptions SourceDiagnosticImmediateDriver.acceptance.
