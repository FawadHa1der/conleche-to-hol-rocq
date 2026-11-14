(** Exact equality of cached executions, including errors and successor
    memo states. Higher-order operations use pointwise equality, with no
    functional-extensionality or semantic-validity assumption. *)
From ConLeche Require Import Syntax BlockInstall CachedState CachedEntry CachedCoreCalls.
Unset Implicit Arguments.
Module CachedPointwise.
Import BlockInstallation CachedState CachedCoreCalls.
Definition Same{A}(x y:CheckCM A):=forall s,x s=y s.
Theorem reflexive A(x:CheckCM A):Same x x.
Proof. intro;reflexivity. Qed.
Theorem bind_same A B(x y:CheckCM A)(f g:A->CheckCM B):
 Same x y->(forall a,Same(f a)(g a))->Same(bindC x f)(bindC y g).
Proof.
 intros X F s;unfold bindC;rewrite X;destruct(y s)as[e|[a post]];[reflexivity|apply F].
Qed.
Theorem eager A eager(x y:CheckCM A):Same x y->Same(withEagerMemos eager x)(withEagerMemos eager y).
Proof. intros H s;unfold withEagerMemos;destruct(enterEager eager s)as[saved start];rewrite H;reflexivity. Qed.
Theorem unary field f g:(forall d e,Same(f d e)(g d e))->forall d e,Same(CachedEntry.memoEI field f d e)(CachedEntry.memoEI field g d e).
Proof. intros H d e s;unfold CachedEntry.memoEI;rewrite H;reflexivity. Qed.
Theorem boolean f g:(forall d a b,Same(f d a b)(g d a b))->forall d a b,Same(CachedEntry.memoBI f d a b)(CachedEntry.memoBI g d a b).
Proof. intros H d a b s;unfold CachedEntry.memoBI;rewrite H;reflexivity. Qed.
Record Calls(p q:CoreFnsI):Prop:=mkCalls{
 core:forall cheap d e,Same(whnfCore p cheap d e)(whnfCore q cheap d e);
 normal:forall d e,Same(whnf p d e)(whnf q d e);
 infer:forall d e,Same(CachedCoreCalls.infer p d e)(CachedCoreCalls.infer q d e);
 equal:forall d a b,Same(defeq p d a b)(defeq q d a b);
 equal_eager:forall d a b,Same(defeqE p d a b)(defeqE q d a b);
 infer_io:forall d e,Same(inferIO p d e)(inferIO q d e)}.
Theorem io p q:Calls p q->Calls(ioView p)(ioView q).
Proof.
 intros H;constructor;cbn[ioView whnfCore whnf CachedCoreCalls.infer defeq defeqE inferIO].
 - exact(core p q H).
 - exact(normal p q H).
 - exact(infer_io p q H).
 - exact(equal p q H).
 - exact(equal_eager p q H).
 - exact(infer_io p q H).
Qed.
End CachedPointwise.
Print Assumptions CachedPointwise.bind_same.
Print Assumptions CachedPointwise.io.
