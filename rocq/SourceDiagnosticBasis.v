(** Actual diagnostic basis and quotient installation. The pinned Eq
    prerequisite precedes duplicate checks; matching non-type quotient
    records preserve the index and mismatches retain their exact wording. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourcePins SourceCanon BasisSyntax BlockInstall
 SourceBasisStage CachedBasisStage CachedQuotientStage
 DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticValues.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticBasis.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Definition text:=ScanTypes.bytes.
Definition one fe ci:=S.bind(S.lift(R.guard(negb(isSome(SourceIndex.find fe(ci_name ci))))Invalid DuplicateName
 (text("duplicate declaration "%string)++DisplayName.render(ci_name ci))))(fun _=>S.ret(SourceIndex.push fe ci)).
Fixpoint many fe ds:=match ds with []=>S.ret fe|ci::rest=>S.bind(one fe ci)(fun next=>many next rest)end.
Definition check fe kind:=S.bind(S.lift(R.guard(CachedBasisStage.prerequisite fe kind)Unsupported MissingContainer
 (text("quotient basis requires the pinned Eq basis"%string))))(fun _=>many fe(SourceBasisStage.declarations kind)).
Definition mismatch kind:=text(match kind with QSound=>"quotient soundness axiom mismatch"%string|_=>"quotient declaration mismatch"%string end).
Definition quotient fe k cv:=if SourcePins.quotPinHit k cv then
 match k with QType=>check fe BasisQuot|_=>S.ret fe end
 else S.lift(R.fail Unsupported FormerTelescope(mismatch k)).
Definition sound (fe:SourceIndex.Indexed) cv:=if SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw then S.ret fe
 else S.lift(R.fail Unsupported FormerTelescope(text("quotient soundness axiom mismatch"%string))).
Theorem one_refines fe ci:S.Refines(one fe ci)(CachedBasisStage.one fe ci).
Proof.
 unfold one,CachedBasisStage.one;apply S.bind_refines;
 [apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro;apply S.ret_refines].
Qed.
Theorem many_refines ds:forall fe,S.Refines(many fe ds)(CachedBasisStage.many fe ds).
Proof.
 induction ds;intro fe;[apply S.ret_refines|].
 cbn[many CachedBasisStage.many];apply S.bind_refines;[apply one_refines|intro;apply IHds].
Qed.
Theorem check_refines fe kind:S.Refines(check fe kind)(CachedBasisStage.check fe kind).
Proof.
 unfold check,CachedBasisStage.check;apply S.bind_refines;
 [apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro;apply many_refines].
Qed.
Theorem quotient_refines fe k cv:S.Refines(quotient fe k cv)(CachedQuotientStage.check fe k cv).
Proof.
 unfold quotient,CachedQuotientStage.check;destruct(SourcePins.quotPinHit k cv);
 [destruct k;try apply S.ret_refines;apply check_refines|intro s;reflexivity].
Qed.
Theorem sound_refines fe cv:S.Refines(sound fe cv)(CachedQuotientStage.sound fe cv).
Proof.
 unfold sound,CachedQuotientStage.sound;destruct(SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.quotSoundRaw);intro s;reflexivity.
Qed.
End SourceDiagnosticBasis.
Print Assumptions SourceDiagnosticBasis.check_refines.
Print Assumptions SourceDiagnosticBasis.quotient_refines.
