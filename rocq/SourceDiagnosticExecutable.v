(** The complete actual diagnostic-preserving six-slot cached knot.
    Relatedness is constructed by fuel induction, including the previous
    eager tower; it is no longer a hypothesis of this executable. *)
From ConLeche Require Import Syntax CoreDefEq CoreKnot CachedEntry CachedExecutable
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticMemo SourceDiagnosticFuel
 SourceDiagnosticCoreLoop SourceDiagnosticNormalLoop SourceDiagnosticInference SourceDiagnosticEquality.
Unset Implicit Arguments.
Module SourceDiagnosticExecutable.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module M:=SourceDiagnosticMemo.
Local Opaque CoreKnot.checkFuel.
Fixpoint knot mode fe fuel:C.CoreFns:=match fuel with
 |0=>SourceDiagnosticFuel.zero
 |S n=>C.mkCoreFns
 (fun cheap=>M.unary(if cheap then CachedEntry.Cheap else CachedEntry.Core)
   (SourceDiagnosticCoreLoop.body mode(knot mode fe n)fe cheap))
 (M.unary CachedEntry.Whnf(SourceDiagnosticNormalLoop.body(knot mode fe n)fe))
 (M.unary CachedEntry.Infer(SourceDiagnosticInference.inferBodyI(knot mode fe n)fe))
 (M.binary(SourceDiagnosticEquality.bodyI mode(knot mode fe n)fe))
 (fun d a b=>S.withEager(CoreDefEq.eager mode)
   (M.binary(SourceDiagnosticEquality.bodyI(CoreDefEq.toEager mode)(knot(CoreDefEq.toEager mode)fe n)fe)d a b))
 (M.unary CachedEntry.InferIO(SourceDiagnosticInference.inferBodyIOI(knot mode fe n)fe))end.
Definition core mode fe:=knot mode fe CoreKnot.checkFuel.
Theorem knot_related fuel:forall mode fe,C.Related(knot mode fe fuel)(CachedExecutable.knot mode fe fuel).
Proof.
 induction fuel as[|fuel IH];intros mode fe;[apply SourceDiagnosticFuel.related|].
 constructor;cbn[knot CachedExecutable.knot C.whnfCore C.whnf C.infer C.defeq C.defeqE C.inferIO
 CachedCoreCalls.CachedCoreCalls.whnfCore CachedCoreCalls.CachedCoreCalls.whnf
 CachedCoreCalls.CachedCoreCalls.infer CachedCoreCalls.CachedCoreCalls.defeq CachedCoreCalls.CachedCoreCalls.defeqE CachedCoreCalls.CachedCoreCalls.inferIO];intros.
 - apply M.unary_refines;intros;apply SourceDiagnosticCoreLoop.body_refines;apply IH.
 - apply M.unary_refines;intros;apply SourceDiagnosticNormalLoop.body_refines;apply IH.
 - apply M.unary_refines;intros;apply SourceDiagnosticInference.body_refines;apply IH.
 - apply M.binary_refines;intros;apply SourceDiagnosticEquality.body_refines;apply IH.
 - apply S.eager_refines;apply M.binary_refines;intros;apply SourceDiagnosticEquality.body_refines;apply IH.
 - apply M.unary_refines;intros;apply SourceDiagnosticInference.body_refines;apply IH.
Qed.
Theorem core_related mode fe:C.Related(core mode fe)(CachedExecutable.core mode fe).
Proof. apply knot_related. Qed.
End SourceDiagnosticExecutable.
Print Assumptions SourceDiagnosticExecutable.knot_related.
Print Assumptions SourceDiagnosticExecutable.core_related.
