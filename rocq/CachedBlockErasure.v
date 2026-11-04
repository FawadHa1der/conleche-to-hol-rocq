(** A state-erasure relation for checking the pure specialization of the
    stateful block stages. Errors are preserved as well as successful
    outputs; the relation imposes no equality on final memo tables. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState CachedDeclarationChecks CachedBlockOps.
Unset Implicit Arguments.
Module CachedBlockErasure.
Import BlockInstallation CachedState.
Definition erase{A}(r:Result(A*CState)):Result A:=bind r(fun p=>ret(fst p)).
Definition Erases{A}(x:CheckCM A)(y:Result A):Prop:=forall s,erase(x s)=y.
Theorem returns:forall A(a:A),Erases(retC a)(ret a).
Proof. intros;intro s;reflexivity. Qed.
Theorem lifts:forall A(y:Result A),Erases(CachedDeclarationChecks.lift y)y.
Proof. intros A[err|a]s;reflexivity. Qed.
Theorem binds:forall A B(x:CheckCM A)(y:Result A)(f:A->CheckCM B)(g:A->Result B),
  Erases x y->(forall a,Erases(f a)(g a))->Erases(bindC x f)(bind y g).
Proof.
  intros A B x y f g hx hf s;specialize(hx s).
  unfold bindC;destruct(x s)as[err|[a post]];cbn[erase bind fst]in hx|-*;subst y;
    [reflexivity|exact(hf a post)].
Qed.
Theorem flush:Erases flushC(ret tt).
Proof. intro s;reflexivity. Qed.
Theorem guard:forall b kind site,Erases(CachedBlockOps.guard b kind site)(BlockInstallation.guard b kind site).
Proof. intros;apply lifts. Qed.
Theorem unwrap:forall A kind site(o:option A),Erases(CachedBlockOps.unwrap kind site o)(BlockInstallation.unwrap kind site o).
Proof. intros;apply lifts. Qed.
Theorem fail:forall A kind site,Erases(@CachedBlockOps.fail A kind site)(BlockInstallation.fail kind site).
Proof. intros;apply lifts. Qed.
Definition ops(o:CheckerOps):CachedBlockOps.Ops:=CachedBlockOps.mkOps
  (fun fe d e=>CachedDeclarationChecks.lift(opInfer o(SourceIndex.environment fe)d e))
  (fun fe d a b=>CachedDeclarationChecks.lift(opDefEq o(SourceIndex.environment fe)d a b))
  (fun fe d e=>CachedDeclarationChecks.lift(opEnsureSort o(SourceIndex.environment fe)d e))
  (fun fe d e=>CachedDeclarationChecks.lift(opWhnf o(SourceIndex.environment fe)d e)).
Lemma environment:forall env,SourceIndex.environment(SourceIndex.make env)=env.
Proof. intro env;unfold SourceIndex.make;rewrite SourceIndex.build_spec;reflexivity. Qed.
Theorem infer:forall o env d e,Erases(CachedBlockOps.opInfer(ops o)(SourceIndex.make env)d e)(opInfer o env d e).
Proof. intros;unfold ops;cbn[CachedBlockOps.opInfer];rewrite environment;apply lifts. Qed.
Theorem defeq:forall o env d a b,Erases(CachedBlockOps.opDefEq(ops o)(SourceIndex.make env)d a b)(opDefEq o env d a b).
Proof. intros;unfold ops;cbn[CachedBlockOps.opDefEq];rewrite environment;apply lifts. Qed.
Theorem sort:forall o env d e,Erases(CachedBlockOps.opEnsureSort(ops o)(SourceIndex.make env)d e)(opEnsureSort o env d e).
Proof. intros;unfold ops;cbn[CachedBlockOps.opEnsureSort];rewrite environment;apply lifts. Qed.
Theorem whnf:forall o env d e,Erases(CachedBlockOps.opWhnf(ops o)(SourceIndex.make env)d e)(opWhnf o env d e).
Proof. intros;unfold ops;cbn[CachedBlockOps.opWhnf];rewrite environment;apply lifts. Qed.
End CachedBlockErasure.
Print Assumptions CachedBlockErasure.binds.
