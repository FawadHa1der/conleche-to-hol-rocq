(** Exact equality of rich cached executions, including every diagnostic
    byte and successor memo state. Call relations are pointwise and use
    no function extensionality or successful-execution hypothesis. *)
From ConLeche Require Import Syntax CachedState SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticMemo.
Unset Implicit Arguments.
Module SourceDiagnosticPointwise.
Module S:=SourceDiagnosticState.
Module R:=SourceDiagnosticResult.
Module C:=SourceDiagnosticCore.
Definition Same{A}(x y:S.CheckCM A):=forall s,x s=y s.
Theorem reflexive A(x:S.CheckCM A):Same x x.
Proof. intro;reflexivity. Qed.
Theorem bind_same A B(x y:S.CheckCM A)(f g:A->S.CheckCM B):
 Same x y->(forall a,Same(f a)(g a))->Same(S.bind x f)(S.bind y g).
Proof. intros X F s;unfold S.bind;rewrite X;destruct(y s)as[e|[a post]];[reflexivity|apply F]. Qed.
Theorem lift_same A(x y:R.Result A):x=y->Same(S.lift x)(S.lift y).
Proof. intro Equal;subst y;apply reflexive. Qed.
Theorem eager A eager(x y:S.CheckCM A):Same x y->Same(S.withEager eager x)(S.withEager eager y).
Proof. intros H s;unfold S.withEager;destruct(CachedState.enterEager eager s)as[saved start];rewrite H;reflexivity. Qed.
Theorem unary field f g:(forall d e,Same(f d e)(g d e))->forall d e,
 Same(SourceDiagnosticMemo.unary field f d e)(SourceDiagnosticMemo.unary field g d e).
Proof. intros H d e s;unfold SourceDiagnosticMemo.unary;rewrite H;reflexivity. Qed.
Theorem boolean f g:(forall d a b,Same(f d a b)(g d a b))->forall d a b,
 Same(SourceDiagnosticMemo.binary f d a b)(SourceDiagnosticMemo.binary g d a b).
Proof. intros H d a b s;unfold SourceDiagnosticMemo.binary;rewrite H;reflexivity. Qed.
Record Calls(p q:C.CoreFns):Prop:=mkCalls{
 core:forall cheap d e,Same(C.whnfCore p cheap d e)(C.whnfCore q cheap d e);
 normal:forall d e,Same(C.whnf p d e)(C.whnf q d e);
 infer:forall d e,Same(C.infer p d e)(C.infer q d e);
 equal:forall d a b,Same(C.defeq p d a b)(C.defeq q d a b);
 equal_eager:forall d a b,Same(C.defeqE p d a b)(C.defeqE q d a b);
 infer_io:forall d e,Same(C.inferIO p d e)(C.inferIO q d e)}.
Theorem ensure_sort p q:Calls p q->forall d e,Same(C.ensureSort p d e)(C.ensureSort q d e).
Proof. intros Calls d e;unfold C.ensureSort;apply bind_same;[exact(normal p q Calls d e)|intro;apply reflexive]. Qed.
End SourceDiagnosticPointwise.
Print Assumptions SourceDiagnosticPointwise.bind_same.
Print Assumptions SourceDiagnosticPointwise.ensure_sort.
