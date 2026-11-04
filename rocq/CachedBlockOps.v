(** The stateful CheckerOps instance used by Cached/CheckerC. Every
    operation is bound to one index. The generated-rule inference crosses
    to the rule-less recursor overlay and flushes on both sides. *)
From ConLeche Require Import Syntax BlockInstall CoreKnot SourceIndex
  CachedState CachedCoreCalls CachedBinderInference CachedExecutable CachedDeclarationChecks.
Unset Implicit Arguments.
Module CachedBlockOps.
Import BlockInstallation CachedState.
Local Opaque CoreKnot.CoreKnot.checkFuel.
Record Ops:=mkOps{
  opInfer:SourceIndex.Indexed->nat->Expr->CheckCM Expr;
  opDefEq:SourceIndex.Indexed->nat->Expr->Expr->CheckCM bool;
  opEnsureSort:SourceIndex.Indexed->nat->Expr->CheckCM Level;
  opWhnf:SourceIndex.Indexed->nat->Expr->CheckCM Expr
}.
Definition shared mode fuel fe:=let r:=CachedExecutable.knot mode fe fuel in
  mkOps(fun _=>CachedCoreCalls.infer r)(fun _=>CachedCoreCalls.defeq r)
    (fun _=>CachedBinderInference.ensureSortI r)(fun _=>CachedCoreCalls.whnf r).
Definition rule mode fuel fe:=let ops:=shared mode fuel fe in
  mkOps(fun _ d e=>bindC flushC(fun _=>bindC(opInfer ops fe d e)(fun t=>bindC flushC(fun _=>retC t))))
    (opDefEq ops)(opEnsureSort ops)(opWhnf ops).
Definition ret{A}(a:A):CheckCM A:=retC a.
Definition fail{A}kind site:CheckCM A:=CachedDeclarationChecks.lift(BlockInstallation.fail kind site).
Definition guard b kind site:=CachedDeclarationChecks.lift(BlockInstallation.guard b kind site).
Definition unwrap{A}kind site(o:option A):=CachedDeclarationChecks.lift(BlockInstallation.unwrap kind site o).
Definition liftFueled site(o:option bool):=unwrap Exhausted site o.
Declare Scope cached_block_scope.
Delimit Scope cached_block_scope with cb.
Notation "x <- a ;; b" := (bindC a(fun x=>b))(at level 100,a at next level,right associativity):cached_block_scope.
Notation "a ;; b" := (bindC a(fun _=>b))(at level 100,right associativity):cached_block_scope.
Theorem shared_infer:forall mode fuel fe ignored d e,
  opInfer(shared mode fuel fe)ignored d e=CachedCoreCalls.infer(CachedExecutable.knot mode fe fuel)d e.
Proof. reflexivity. Qed.
Theorem rule_infer:forall mode fuel fe ignored d e s t out,
  opInfer(rule mode fuel fe)ignored d e s=BlockInstallation.ret(t,out)->
  exists post,CachedCoreCalls.infer(CachedExecutable.knot mode fe fuel)d e(flushed s)=BlockInstallation.ret(t,post) /\out=flushed post.
Proof.
  intros mode fuel fe ignored d e s t out h.
  change(bindC(CachedCoreCalls.infer(CachedExecutable.knot mode fe fuel)d e)
    (fun t=>bindC flushC(fun _=>retC t))(flushed s)=BlockInstallation.ret(t,out))in h.
  apply CachedDeclarationChecks.bind_run in h as[a[post[ha h]]].
  inversion h;subst;exists post;auto.
Qed.
End CachedBlockOps.
Print Assumptions CachedBlockOps.rule_infer.
