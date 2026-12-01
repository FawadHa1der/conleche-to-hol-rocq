(** Compiler-trust opaque installation keeps old-view recursive checks,
    post-overlay stored pins, exact errors and the final local axiom push. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexBelow SourceTrustStage SourceCheckerSplit
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticReduce
 SourcePromiseState SourcePromiseCore SourcePromiseDeclarationValues SourcePromiseAxiomQueries
 SourcePromiseGuardQueries SourcePromiseQueryGuard SourcePromiseOverlayQueries SourcePromiseMappedState SourcePromiseLocalIndex.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseThinReduce.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Definition certificate r added c value:S.CheckCM unit:=
 S.bind(SourcePromiseQueryGuard.guard(SourcePromiseGuardQueries.andThen(SourcePromiseOverlayQueries.withOverlay bool added(SourcePromiseAxiomQueries.reduceStored c))(SourcePromiseAxiomQueries.reduceElem c))
 Unsupported CoreReductionUnsupported(SourceDiagnosticReduce.named("unsupported compiler-trust opaque declaration ("%string)c(")"%string)))(fun _=>
 S.bind(SourcePromiseQueryGuard.guard(SourcePromiseAxiomQueries.reduceGuard c)Unsupported UnresolvedConstant
 (SourceDiagnosticReduce.named("unsupported compiler-trust opaque spelling ("%string)c(": pin ground constants absent)"%string)))(fun _=>
 S.bind(C.defeq r 0 value(SourceTrustStage.reduceDeclPin c))(fun okPin=>
 S.bind(S.lift(R.guard okPin Unsupported CoreReductionUnsupported
 (SourceDiagnosticReduce.named("unsupported compiler-trust opaque spelling ("%string)c(")"%string))))(fun _=>
 S.bind(C.defeq r 1(EApp value(SourceTrustStage.reduceCertVar c))(SourceTrustStage.reduceCertVar c))(fun ok=>
 S.lift(R.guard ok Internal CoreReductionUnsupported
 (SourceDiagnosticReduce.named("pinned compiler-trust opaque is not the identity ("%string)c(")"%string)))))))).
Definition check r cv value:=S.bind(SourcePromiseDeclarationValues.constant r cv)(fun _=>
 S.bind(S.lift(R.guard(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames)Internal CoreReductionUnsupported
 (SourceDiagnosticReduce.named("opaque "%string)(cv_name cv)(" reached the ordinary step"%string))))(fun _=>
 S.bind(SourcePromiseDeclarationValues.value r SourceCheckerSplit.OpaqueValue cv value)(fun _=>
 S.bind(certificate r[CIAxiom cv](cv_name cv)value)(fun _=>S.ret[CIAxiom cv])))).
Theorem certificate_same fe r q added c value:C.Related fe r q->SourceIndexBelow.Below fe->
 S.Same fe(certificate r added c value)(SourceDiagnosticReduce.certificate q fe(SourceIndex.overlay fe added)c value).
Proof.
 intros Same Below;unfold certificate,SourceDiagnosticReduce.certificate.
 apply S.bind_same.
 - apply SourcePromiseQueryGuard.same;rewrite SourcePromiseGuardQueries.and_exact,SourcePromiseOverlayQueries.exact;[rewrite SourcePromiseAxiomQueries.stored_exact,SourcePromiseAxiomQueries.elem_exact;reflexivity|exact Below].
 - intro;apply S.bind_same;[apply SourcePromiseQueryGuard.same;apply SourcePromiseAxiomQueries.guard_exact|intro].
   apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro okPin].
   apply S.bind_same;[apply S.lift_same|intro].
   apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro;apply S.lift_same].
Qed.
Theorem check_same fe r q cv value:C.Related fe r q->SourceIndexBelow.Below fe->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(check r cv value)(SourceDiagnosticReduce.check q fe cv value).
Proof.
 intros Same Below;unfold check,SourceDiagnosticReduce.check.
 apply M.bind_same;[apply SourcePromiseDeclarationValues.constant_same;exact Same|intro].
 apply M.bind_same;[apply S.lift_same|intro].
 apply M.bind_same;[apply SourcePromiseDeclarationValues.value_same;exact Same|intro].
 apply M.bind_same;[apply certificate_same;assumption|intro;apply M.ret_same].
Qed.
End SourcePromiseThinReduce.
