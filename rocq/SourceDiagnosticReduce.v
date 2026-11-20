(** Full diagnostic compiler-trust opaque checking. The old index supplies
    both comparisons; only the stored-shape guard sees the post overlay.
    Installation occurs after every source check succeeds. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceTrustStage SourceCheckerSplit
 CachedAxiomPins CachedReduceCertificate CachedReduceStage DisplayName ScanTypes
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticDeclarationValues SourceDiagnosticValues.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticReduce.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module T:=SourceTrustStage.
Definition named prefix c suffix:=ScanTypes.bytes prefix++DisplayName.render c++ScanTypes.bytes suffix.
Definition certificate r fe after c value:S.CheckCM unit:=
 S.bind(S.lift(R.guard(CachedAxiomPins.reduceStored after c&&CachedAxiomPins.reduceElem fe c)Unsupported CoreReductionUnsupported
 (named("unsupported compiler-trust opaque declaration ("%string)c(")"%string))))(fun _=>
 S.bind(S.lift(R.guard(CachedAxiomPins.reduceGuard fe c)Unsupported UnresolvedConstant
 (named("unsupported compiler-trust opaque spelling ("%string)c(": pin ground constants absent)"%string))))(fun _=>
 S.bind(C.defeq r 0 value(T.reduceDeclPin c))(fun okPin=>
 S.bind(S.lift(R.guard okPin Unsupported CoreReductionUnsupported
 (named("unsupported compiler-trust opaque spelling ("%string)c(")"%string))))(fun _=>
 S.bind(C.defeq r 1(EApp value(T.reduceCertVar c))(T.reduceCertVar c))(fun ok=>
 S.lift(R.guard ok Internal CoreReductionUnsupported
 (named("pinned compiler-trust opaque is not the identity ("%string)c(")"%string)))))))).
Definition check r fe cv value:=S.bind(SourceDiagnosticDeclarationValues.constant r fe cv)(fun _=>
 S.bind(S.lift(R.guard(Name_mem(cv_name cv)T.reduceOpNames)Internal CoreReductionUnsupported
 (named("opaque "%string)(cv_name cv)(" reached the ordinary step"%string))))(fun _=>
 S.bind(SourceDiagnosticDeclarationValues.value r SourceCheckerSplit.OpaqueValue fe cv value)(fun _=>
 S.bind(certificate r fe(SourceIndex.overlay fe[CIAxiom cv])(cv_name cv)value)(fun _=>
 S.ret(SourceIndex.push fe(CIAxiom cv)))))).
Theorem certificate_refines r q fe after c value:C.Related r q->
 S.Refines(certificate r fe after c value)(CachedReduceCertificate.check q fe after c value).
Proof.
 intro Same;unfold certificate,CachedReduceCertificate.check.
 do 2(apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro]).
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intro okPin].
 apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intro;apply SourceDiagnosticValues.lift_same;apply R.erase_guard].
Qed.
Theorem check_refines r q fe cv value:C.Related r q->S.Refines(check r fe cv value)(CachedReduceStage.check q fe cv value).
Proof.
 intro Same;unfold check,CachedReduceStage.check.
 apply S.bind_refines;[apply SourceDiagnosticDeclarationValues.constant_refines;exact Same|intro].
 apply S.bind_refines;[apply SourceDiagnosticValues.lift_same;apply R.erase_guard|intro].
 apply S.bind_refines;[apply SourceDiagnosticDeclarationValues.value_refines;exact Same|intro].
 apply S.bind_refines;[apply certificate_refines;exact Same|intro;apply S.ret_refines].
Qed.
End SourceDiagnosticReduce.
Print Assumptions SourceDiagnosticReduce.check_refines.
