(** The actual immediate dispatcher, including its concrete general-block
    branch, reproduces a finite pure source declaration. The resulting
    flushed cache can be used at the next installation boundary. *)
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot SourceIndex SourceCheckDecl SourceInductiveStage
  SourceDeclarationAcceptance SourcePins CachedState CachedInvariant CachedExecutable CachedDeclarationChecks CachedBlockStatic
  CachedBlockTail CachedBlockSimulation CachedImmediate CachedImmediateAcceptance CachedBasisStage.
Unset Implicit Arguments.
Module CachedGeneralImmediate.
Import BlockInstallation CachedState CachedInvariant CachedDeclarationChecks.
Module B:=InductiveBlocks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Theorem check:forall mode cachedFuel pins env d s fe out,CachedBlockStatic.Holds env->CSOK mode env s->
  CachedImmediate.check mode cachedFuel pins(CachedBlockTail.checkBlock mode cachedFuel)(SourceIndex.make env)d s=ret(fe,out)->
  exists fuel next,fe=SourceIndex.make next/\
    SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env d=ret next/\
    CSOK mode next(flushed out).
Proof.
  intros mode cachedFuel pins env d s fe out hs hc hr.
  assert(ordinary:SourceDeclarationAcceptance.Supported d->exists fuel next,fe=SourceIndex.make next/\
    SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env d=ret next/\CSOK mode next(flushed out)).
  { intro hd;destruct(CachedImmediateAcceptance.success mode cachedFuel env(CachedBlockStatic.related env hs mode cachedFuel)
      (CachedBlockStatic.scopes env hs)pins(CachedBlockTail.checkBlock mode cachedFuel)d s fe out hd hc hr)as[ho[f[next[hf hp]]]].
    exists f,next;split;[exact hf|split;[exact hp|exact(CachedInvariant.flush mode next mode env out ho)]]. }
  destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];try(apply ordinary;exact I).
  destruct(SourcePins.basisPinHit block)as[k|]eqn:hk;[apply ordinary;exists k;exact hk|].
  cbn[CachedImmediate.check]in hr;unfold CachedImmediate.inductive in hr;rewrite hk in hr.
  apply bind_run in hr as[[][post[hparams hr]]];apply lift_run in hparams as[hparams he];subst post.
  destruct(B.blockParts np block)as[p|]eqn:hp.
  - destruct(CachedBlockSimulation.check mode cachedFuel env s block p fe out hs hc hr)as[f[next[hf[hb[hstatic[ho hflush]]]]]].
    exists f,next;split;[exact hf|split].
    + cbn[SourceCheckDecl.check];unfold SourceInductiveStage.inductive;rewrite hk,hparams;cbn[bind ret];rewrite hp;exact hb.
    + exact(CachedInvariant.flush mode next mode next out ho).
  - exfalso;exact(CachedImmediate.shapeless_never _ _ _ _ _ _ hr).
Qed.
Theorem step:forall mode cachedFuel pins env d s fe out,CachedBlockStatic.Holds env->CSOK mode env s->
  CachedImmediate.step mode cachedFuel pins(CachedBlockTail.checkBlock mode cachedFuel)(SourceIndex.make env)d s=ret(fe,out)->
  exists fuel next,fe=SourceIndex.make next/\
    SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env d=ret next/\CSOK mode next(flushed out).
Proof. intros;rewrite CachedImmediate.flush_before_check in H1;eapply check;[exact H|exact(CachedInvariant.flush mode env mode env s H0)|exact H1]. Qed.
End CachedGeneralImmediate.
Print Assumptions CachedGeneralImmediate.check.
Print Assumptions CachedGeneralImmediate.step.
