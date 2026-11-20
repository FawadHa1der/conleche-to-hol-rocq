(** The complete actual weak-head loop with source diagnostics: core,
    native reduction, then stored delta and tail continuation. Exhaustion
    is the source internal whnf-loop error, not a decline. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreReduction CachedNormalLoop
 ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticNative SourceDiagnosticUnfold.
Unset Implicit Arguments.
Module SourceDiagnosticNormalLoop.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Local Opaque CoreReduction.whnfLoopFuel.
Definition step r fe d(k:Expr->S.CheckCM Expr)e:=S.bind(C.whnfCore r false d e)(fun e1=>
 S.bind(SourceDiagnosticNative.reduce r fe d e1)(fun native=>match native with Some e2=>k e2
 |None=>S.bind(SourceDiagnosticUnfold.unfoldDefinition fe e1)(fun delta=>match delta with
 |Some e2=>k e2|None=>S.ret e1 end)end)).
Fixpoint loop r fe d budget e:S.CheckCM Expr:=match budget with
 |0=>fun _=>R.fail BlockInstallation.Internal BlockInstallation.CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: whnf loop"%string))
 |S n=>step r fe d(loop r fe d n)e end.
Definition body r fe d e:=loop r fe d CoreReduction.whnfLoopFuel e.
Theorem step_refines r q fe d k old e:C.Related r q->(forall value,S.Refines(k value)(old value))->
 S.Refines(step r fe d k e)(CachedNormalLoop.stepI q fe d old e).
Proof.
 intros Same Next;unfold step,CachedNormalLoop.stepI;apply S.bind_refines;[exact(C.related_whnfCore r q Same false d e)|intro head].
 apply S.bind_refines;[apply SourceDiagnosticNative.reduce_refines;exact Same|intros[term|]];[apply Next|].
 apply S.bind_refines;[apply SourceDiagnosticUnfold.refines|intros[term|];[apply Next|apply S.ret_refines]].
Qed.
Theorem loop_refines r q fe d budget:C.Related r q->forall e,S.Refines(loop r fe d budget e)(CachedNormalLoop.loopI q fe d budget e).
Proof.
 intro Same;induction budget as[|budget IH];intro e;[intro s;reflexivity|].
 cbn[loop CachedNormalLoop.loopI];apply step_refines;[exact Same|exact IH].
Qed.
Theorem body_refines r q fe d e:C.Related r q->S.Refines(body r fe d e)(CachedNormalLoop.bodyI q fe d e).
Proof. intro Same;apply loop_refines;exact Same. Qed.
End SourceDiagnosticNormalLoop.
Print Assumptions SourceDiagnosticNormalLoop.body_refines.
