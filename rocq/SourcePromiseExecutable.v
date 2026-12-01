(** The complete actual diagnostic-preserving six-slot cached knot.
    Relatedness is constructed by fuel induction, including the previous
    eager tower; it is no longer a hypothesis of this executable. *)
From ConLeche Require Import Syntax CoreDefEq CoreKnot CachedEntry CachedExecutable
 SourcePromiseState SourcePromiseCore SourcePromiseMemo SourcePromiseFuel
 SourcePromiseCoreLoop SourcePromiseNormalLoop SourcePromiseInference SourcePromiseEquality SourceDiagnosticCore SourceDiagnosticExecutable.
Unset Implicit Arguments.
Module SourcePromiseExecutable.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module M:=SourcePromiseMemo.
Local Opaque CoreKnot.checkFuel.
Fixpoint knot mode fuel:C.CoreFns:=match fuel with
 |0=>SourcePromiseFuel.zero
 |S n=>C.mkCoreFns
 (fun cheap=>M.unary(if cheap then CachedEntry.Cheap else CachedEntry.Core)
   (SourcePromiseCoreLoop.body mode(knot mode n)cheap))
 (M.unary CachedEntry.Whnf(SourcePromiseNormalLoop.body(knot mode n)))
 (M.unary CachedEntry.Infer(SourcePromiseInference.inferBodyI(knot mode n)))
 (M.binary(SourcePromiseEquality.bodyI mode(knot mode n)))
 (fun d a b=>S.withEager(CoreDefEq.eager mode)
   (M.binary(SourcePromiseEquality.bodyI(CoreDefEq.toEager mode)(knot(CoreDefEq.toEager mode)n))d a b))
 (M.unary CachedEntry.InferIO(SourcePromiseInference.inferBodyIOI(knot mode n)))end.
Definition core mode:=knot mode CoreKnot.checkFuel.
Theorem knot_related fuel:forall mode fe,C.Related fe(knot mode fuel)(SourceDiagnosticExecutable.knot mode fe fuel).
Proof.
 induction fuel as[|fuel IH];intros mode fe;[apply SourcePromiseFuel.related|].
 constructor;cbn[knot SourceDiagnosticExecutable.knot C.whnfCore C.whnf C.infer C.defeq C.defeqE C.inferIO
 SourceDiagnosticCore.whnfCore SourceDiagnosticCore.whnf SourceDiagnosticCore.infer
 SourceDiagnosticCore.defeq SourceDiagnosticCore.defeqE SourceDiagnosticCore.inferIO];intros.
 - apply M.unary_same;intros;apply SourcePromiseCoreLoop.body_refines;apply IH.
 - apply M.unary_same;intros;apply SourcePromiseNormalLoop.body_refines;apply IH.
 - apply M.unary_same;intros;apply SourcePromiseInference.body_same;apply IH.
 - apply M.binary_same;intros;apply SourcePromiseEquality.body_refines;apply IH.
 - apply S.eager_same;apply M.binary_same;intros;apply SourcePromiseEquality.body_refines;apply IH.
 - apply M.unary_same;intros;apply SourcePromiseInference.body_same;apply IH.
Qed.
Theorem core_related mode fe:C.Related fe(core mode)(SourceDiagnosticExecutable.core mode fe).
Proof. apply knot_related. Qed.
End SourcePromiseExecutable.
Print Assumptions SourcePromiseExecutable.knot_related.
Print Assumptions SourcePromiseExecutable.core_related.
