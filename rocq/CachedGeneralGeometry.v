(** Immediate-phase geometry for the concrete cached installer, including
    general blocks with new tables. Syntax backing suffices; no prior
    semantic model or restriction on the declaration family is assumed. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceIndex SourceCheckDecl SourceInductiveStage
  SourceDeclarationAcceptance SourceEnvironmentPrefix SourceGeneralPrefix SourceBlockGeometry SourceStaticClosure
  CachedState CachedInvariant CachedBlockStatic CachedBlockTail CachedImmediate CachedImmediateGeometry
  CachedGeneralImmediate CachedTwoPhaseReplay.
Unset Implicit Arguments.
Module CachedGeneralGeometry.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Theorem check:forall mode cachedFuel pins env d s fe out,
  CachedBlockStatic.Holds env->SourceEnvironmentPrefix.Unique env->CSOK mode env s->
  CachedImmediate.check mode cachedFuel pins(CachedBlockTail.checkBlock mode cachedFuel)(SourceIndex.make env)d s=ret(fe,out)->
  exists next,fe=SourceIndex.make next/\CachedBlockStatic.Holds next/\SourceGeneralPrefix.Extends env next/\SourceEnvironmentPrefix.Unique next.
Proof.
  intros mode cachedFuel pins env d s fe out hs hu hc hr.
  destruct(CachedGeneralImmediate.check _ _ _ _ _ _ _ _ hs hc hr)as[f[next[hf[hp ho]]]].
  exists next;split;[exact hf|split;[eapply SourceStaticClosure.declaration;[exact hs|exact hp]|]].
  assert(ordinary:SourceDeclarationAcceptance.Supported d->SourceGeneralPrefix.Extends env next/\SourceEnvironmentPrefix.Unique next).
  { intro hd;destruct(CachedImmediateGeometry.check _ _ _ _ _ _ _ _ _ hd hr)as[env'[hf'[he hu']]].
    rewrite hf in hf';apply CachedTwoPhaseReplay.index_injective in hf';subst env'.
    split;[apply SourceGeneralPrefix.constant_only;[exact he|apply hu';exact hu]|apply hu';exact hu]. }
  destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];try(apply ordinary;exact I).
  destruct(SourceInductiveStage.inductive_run _ _ _ _ _ hp)as[[k[hk hb]]|[hk[hparams[p[hparts hb]]]]].
  - apply ordinary;exists k;exact hk.
  - destruct(SourceBlockGeometry.block _ _ _ _ _ hb)as[he hu'];split;[exact he|apply hu';exact hu].
Qed.
Theorem step:forall mode cachedFuel pins env d s fe out,CachedBlockStatic.Holds env->SourceEnvironmentPrefix.Unique env->
  CachedImmediate.step mode cachedFuel pins(CachedBlockTail.checkBlock mode cachedFuel)(SourceIndex.make env)d s=ret(fe,out)->
  CSOK mode env s->exists next,fe=SourceIndex.make next/\CachedBlockStatic.Holds next/\SourceGeneralPrefix.Extends env next/\SourceEnvironmentPrefix.Unique next.
Proof. intros;rewrite CachedImmediate.flush_before_check in H1;eapply check;[exact H|exact H0|exact(CachedInvariant.flush mode env mode env s H2)|exact H1]. Qed.
End CachedGeneralGeometry.
Print Assumptions CachedGeneralGeometry.check.
