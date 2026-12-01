(** Compiler-trust opaque installation keeps old-view recursive checks,
    post-overlay stored pins, exact errors and the final local axiom push. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexBelow SourceTrustStage SourceCheckerSplit
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticReduce
 SourcePromiseState SourcePromiseCore SourcePromiseDeclarationValues SourcePromiseAxiomQueries
 SourcePromiseGuardQueries SourcePromiseQueryGuard SourcePromiseOverlayQueries SourcePromiseMappedState SourcePromiseLocalIndex.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseReduce.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module R:=SourceDiagnosticResult.
Module A:=SourcePromiseAxiomQueries.
Module G:=SourcePromiseGuardQueries.
Module O:=SourcePromiseOverlayQueries.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Module D:=SourceDiagnosticReduce.
Module T:=SourceTrustStage.
Definition certificate r added c value:S.CheckCM unit:=
 S.bind(SourcePromiseQueryGuard.guard(G.andThen(O.withOverlay bool added(A.reduceStored c))(A.reduceElem c))
 Unsupported CoreReductionUnsupported(D.named("unsupported compiler-trust opaque declaration ("%string)c(")"%string)))(fun _=>
 S.bind(SourcePromiseQueryGuard.guard(A.reduceGuard c)Unsupported UnresolvedConstant
 (D.named("unsupported compiler-trust opaque spelling ("%string)c(": pin ground constants absent)"%string)))(fun _=>
 S.bind(C.defeq r 0 value(T.reduceDeclPin c))(fun okPin=>
 S.bind(S.lift(R.guard okPin Unsupported CoreReductionUnsupported
 (D.named("unsupported compiler-trust opaque spelling ("%string)c(")"%string))))(fun _=>
 S.bind(C.defeq r 1(EApp value(T.reduceCertVar c))(T.reduceCertVar c))(fun ok=>
 S.lift(R.guard ok Internal CoreReductionUnsupported
 (D.named("pinned compiler-trust opaque is not the identity ("%string)c(")"%string)))))))).
Definition check r cv value:=S.bind(SourcePromiseDeclarationValues.constant r cv)(fun _=>
 S.bind(S.lift(R.guard(Name_mem(cv_name cv)T.reduceOpNames)Internal CoreReductionUnsupported
 (D.named("opaque "%string)(cv_name cv)(" reached the ordinary step"%string))))(fun _=>
 S.bind(SourcePromiseDeclarationValues.value r SourceCheckerSplit.OpaqueValue cv value)(fun _=>
 S.bind(certificate r[CIAxiom cv](cv_name cv)value)(fun _=>S.ret[CIAxiom cv])))).
Theorem certificate_same fe r q added c value:C.Related fe r q->SourceIndexBelow.Below fe->
 S.Same fe(certificate r added c value)(D.certificate q fe(SourceIndex.overlay fe added)c value).
Proof.
 intros Same Below;unfold certificate,D.certificate.
 apply S.bind_same.
 - apply SourcePromiseQueryGuard.same;rewrite G.and_exact,O.exact;[rewrite A.stored_exact,A.elem_exact;reflexivity|exact Below].
 - intro;apply S.bind_same;[apply SourcePromiseQueryGuard.same;apply A.guard_exact|intro].
   apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro okPin].
   apply S.bind_same;[apply S.lift_same|intro].
   apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro;apply S.lift_same].
Qed.
Theorem check_same fe r q cv value:C.Related fe r q->SourceIndexBelow.Below fe->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)(check r cv value)(D.check q fe cv value).
Proof.
 intros Same Below;unfold check,D.check.
 apply M.bind_same;[apply SourcePromiseDeclarationValues.constant_same;exact Same|intro].
 apply M.bind_same;[apply S.lift_same|intro].
 apply M.bind_same;[apply SourcePromiseDeclarationValues.value_same;exact Same|intro].
 apply M.bind_same;[apply certificate_same;assumption|intro;apply M.ret_same].
Qed.
End SourcePromiseReduce.
Print Assumptions SourcePromiseReduce.check_same.
