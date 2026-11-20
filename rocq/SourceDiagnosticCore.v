(** Source cached core entry points retain full diagnostics. The erasure is
    the existing six-slot core record, with no callback outcome oracle.
    The complete recursive diagnostic knot is a separate construction. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax BlockInstall CachedCoreCalls CachedBinderInference
 ScanTypes SourceDiagnosticResult SourceDiagnosticState.
Unset Implicit Arguments.
Module SourceDiagnosticCore.
Module S:=SourceDiagnosticState.
Module R:=SourceDiagnosticResult.
Record CoreFns:=mkCoreFns{
 whnfCore:bool->nat->Expr->S.CheckCM Expr;
 whnf:nat->Expr->S.CheckCM Expr;
 infer:nat->Expr->S.CheckCM Expr;
 defeq:nat->Expr->Expr->S.CheckCM bool;
 defeqE:nat->Expr->Expr->S.CheckCM bool;
 inferIO:nat->Expr->S.CheckCM Expr}.
Definition erase r:=CachedCoreCalls.mkCoreFnsI
 (fun cheap d e=>S.erase(whnfCore r cheap d e))
 (fun d e=>S.erase(whnf r d e))(fun d e=>S.erase(infer r d e))
 (fun d a b=>S.erase(defeq r d a b))(fun d a b=>S.erase(defeqE r d a b))
 (fun d e=>S.erase(inferIO r d e)).
Definition ensureSort r d e:S.CheckCM Level:=S.bind(whnf r d e)(fun w=>match w with
 |ESort u=>S.ret u|_=>S.lift(R.fail BlockInstallation.Invalid BlockInstallation.FormerSort(ScanTypes.bytes("expected a sort"%string)))end).
Theorem ensure_sort r d e:S.Refines(ensureSort r d e)(CachedBinderInference.ensureSortI(erase r)d e).
Proof.
 unfold ensureSort,CachedBinderInference.ensureSortI;apply S.bind_refines;[intro s;reflexivity|intro w;destruct w;intro s;reflexivity].
Qed.
Record Related(r:CoreFns)(q:CachedCoreCalls.CoreFnsI):Prop:=mkRelated{
 related_whnfCore:forall cheap d e,S.Refines(whnfCore r cheap d e)(CachedCoreCalls.whnfCore q cheap d e);
 related_whnf:forall d e,S.Refines(whnf r d e)(CachedCoreCalls.whnf q d e);
 related_infer:forall d e,S.Refines(infer r d e)(CachedCoreCalls.infer q d e);
 related_defeq:forall d a b,S.Refines(defeq r d a b)(CachedCoreCalls.defeq q d a b);
 related_defeqE:forall d a b,S.Refines(defeqE r d a b)(CachedCoreCalls.defeqE q d a b);
 related_inferIO:forall d e,S.Refines(inferIO r d e)(CachedCoreCalls.inferIO q d e)}.
Theorem erased_related r:Related r(erase r).
Proof. constructor;intros;intro s;reflexivity. Qed.
Theorem sort_refines r q d e:Related r q->S.Refines(ensureSort r d e)(CachedBinderInference.ensureSortI q d e).
Proof.
 intro Same;unfold ensureSort,CachedBinderInference.ensureSortI;apply S.bind_refines;[exact(related_whnf r q Same d e)|intro w;destruct w;intro s;reflexivity].
Qed.
End SourceDiagnosticCore.
Print Assumptions SourceDiagnosticCore.ensure_sort.
