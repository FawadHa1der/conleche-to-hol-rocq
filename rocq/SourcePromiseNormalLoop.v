(** The full weak-head loop executes core normalization, native guards
    and unfolding queries in their source order. Loop exhaustion retains
    the exact diagnostic; recursive slot correspondence is compositional. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreReduction ScanTypes SourceDiagnosticResult SourceDiagnosticNormalLoop
 SourcePromiseState SourcePromiseCore SourcePromiseNative SourcePromiseUnfold.
Unset Implicit Arguments.
Module SourcePromiseNormalLoop.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Local Opaque CoreReduction.whnfLoopFuel.
Definition step r d(k:Expr->S.CheckCM Expr)e:=S.bind(C.whnfCore r false d e)(fun e1=>
 S.bind(SourcePromiseNative.reduce r d e1)(fun native=>match native with Some e2=>k e2
 |None=>S.bind(SourcePromiseUnfold.unfoldDefinition e1)(fun delta=>match delta with
 |Some e2=>k e2|None=>S.ret e1 end)end)).
Fixpoint loop r d budget e:S.CheckCM Expr:=match budget with
 |0=>S.lift(R.fail BlockInstallation.Internal BlockInstallation.CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: whnf loop"%string)))
 |S n=>step r d(loop r d n)e end.
Definition body r d e:=loop r d CoreReduction.whnfLoopFuel e.
Theorem step_refines fe r q d k old e:C.Related fe r q->(forall value,S.Same fe(k value)(old value))->
 S.Same fe(step r d k e)(SourceDiagnosticNormalLoop.step q fe d old e).
Proof.
 intros Same Next;unfold step,SourceDiagnosticNormalLoop.step;apply S.bind_same;[exact(C.related_whnfCore fe r q Same false d e)|intro head].
 apply S.bind_same;[apply SourcePromiseNative.same;exact Same|intros[term|]];[apply Next|].
 apply S.bind_same;[apply SourcePromiseUnfold.same|intros[term|];[apply Next|apply S.ret_same]].
Qed.
Theorem loop_refines fe r q d budget:C.Related fe r q->forall e,S.Same fe(loop r d budget e)(SourceDiagnosticNormalLoop.loop q fe d budget e).
Proof.
 intro Same;induction budget as[|budget IH];intro e;[intro s;reflexivity|].
 cbn[loop SourceDiagnosticNormalLoop.loop];apply step_refines;[exact Same|exact IH].
Qed.
Theorem body_refines fe r q d e:C.Related fe r q->S.Same fe(body r d e)(SourceDiagnosticNormalLoop.body q fe d e).
Proof. intro Same;apply loop_refines;exact Same. Qed.
End SourcePromiseNormalLoop.
Print Assumptions SourcePromiseNormalLoop.body_refines.
