(** Diagnostic-preserving StateT over the actual cached state. Failure still
    discards the successor state; flush and eager memo transactions retain
    exactly the existing source state behavior. *)
From ConLeche Require Import BlockInstall CachedState SourceDiagnosticResult.
Unset Implicit Arguments.
Module SourceDiagnosticState.
Module R:=SourceDiagnosticResult.
Definition CheckCM A:=CachedState.CState->R.Result(A*CachedState.CState).
Definition ret{A}(a:A):CheckCM A:=fun s=>R.ret(a,s).
Definition bind{A B}(x:CheckCM A)(f:A->CheckCM B):CheckCM B:=fun s=>R.bind(x s)(fun p=>f(fst p)(snd p)).
Definition lift{A}(x:R.Result A):CheckCM A:=fun s=>R.bind x(fun a=>R.ret(a,s)).
Definition flush:CheckCM unit:=fun s=>R.ret(tt,CachedState.flushed s).
Definition erase{A}(x:CheckCM A):CachedState.CheckCM A:=fun s=>R.erase(x s).
Definition Refines{A}(x:CheckCM A)(y:CachedState.CheckCM A):Prop:=forall s,erase x s=y s.
Theorem ret_refines A(a:A):Refines(ret a)(CachedState.retC a).
Proof. intro s;reflexivity. Qed.
Theorem bind_refines A B(x:CheckCM A)(y:CachedState.CheckCM A)(f:A->CheckCM B)(g:A->CachedState.CheckCM B):
 Refines x y->(forall a,Refines(f a)(g a))->Refines(bind x f)(CachedState.bindC y g).
Proof.
 intros First Next s;unfold erase,bind,CachedState.bindC;rewrite <-(First s);unfold erase.
 destruct(x s)as[error|[a post]];[reflexivity|apply Next].
Qed.
Theorem lift_refines A(x:R.Result A):Refines(lift x)(fun s=>BlockInstallation.bind(R.erase x)(fun a=>BlockInstallation.ret(a,s))).
Proof. intros s;destruct x;reflexivity. Qed.
Theorem flush_refines:Refines flush CachedState.flushC.
Proof. intro s;reflexivity. Qed.
Definition withEager{A}eager(x:CheckCM A):CheckCM A:=fun s=>
 let '(saved,start):=CachedState.enterEager eager s in
 R.bind(x start)(fun p=>R.ret(fst p,CachedState.leaveEager(snd p)saved)).
Theorem eager_refines A eager(x:CheckCM A)(y:CachedState.CheckCM A):Refines x y->
 Refines(withEager eager x)(CachedState.withEagerMemos eager y).
Proof.
 intros Same s;unfold erase,withEager,CachedState.withEagerMemos;destruct(CachedState.enterEager eager s)as[saved start].
 rewrite <-(Same start);unfold erase;destruct(x start)as[error|[a post]];reflexivity.
Qed.
End SourceDiagnosticState.
Print Assumptions SourceDiagnosticState.bind_refines.
Print Assumptions SourceDiagnosticState.eager_refines.
