(** Generated rule inference crosses to a bare-recursion overlay and
    flushes on both sides, exactly as the source ShadowOps implementation. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceFrame SourceIndex
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBinderInference
  CachedExecutable CachedBlockOps.
Unset Implicit Arguments.
Module CachedRuleQueries.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition inference r d e:=bindC flushC(fun _=>bindC(CachedCoreCalls.infer r d e)(fun t=>bindC flushC(fun _=>retC t))).
Definition operations r:=CachedBlockOps.mkOps(fun _=>inference r)(fun _=>CachedCoreCalls.defeq r)
  (fun _=>CachedBinderInference.ensureSortI r)(fun _=>CachedCoreCalls.whnf r).
Theorem actual:forall mode fuel fe,CachedBlockOps.rule mode fuel fe=operations(CachedExecutable.knot mode fe fuel).
Proof. reflexivity. Qed.
Theorem run:forall mode envT envR r,CachedFramedCalls.Related mode envR r->forall s d e ty out,
  CSOK mode envT s->Frame d e->inference r d e s=ret(ty,out)->
  CSOK mode envT out/\exists fuel,CoreReduction.infer(CoreKnot.pureKnot mode fuel)envR d e=ret ty.
Proof.
  intros mode envT envR r calls s d e ty out hs he hr;unfold inference in hr.
  apply bind_run in hr as[[][post[hflush hr]]];inversion hflush;subst post.
  apply bind_run in hr as[v[post[hi hr]]];apply bind_run in hr as[[][final[hflush' hr]]];inversion hflush';subst final.
  inversion hr;subst ty out.
  destruct(CachedFramedCalls.inference mode envR r calls(flushed s)d e
    (CachedInvariant.flush mode envR mode envT s hs)he v post hi)as[hp[_[f hf]]].
  split;[exact(CachedInvariant.flush mode envT mode envR post hp)|exists f;exact hf].
Qed.
End CachedRuleQueries.
Print Assumptions CachedRuleQueries.run.
