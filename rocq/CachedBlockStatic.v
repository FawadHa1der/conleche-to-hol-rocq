(** The syntactic backing required by the cached core crosses an actual
    former-installation boundary. No temporary semantic model is assumed:
    the source former witness supplies the new scopes before the flush. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot SourceIndex SourceScopes
  SourceProjectionFrames BlockProjectionScopes FlatConstructorInstall TemporarySyntaxScopes
  CachedState CachedInvariant CachedStoredFrames CachedIotaFrames CachedFramedCalls CachedExecutable CachedKnotSimulation
  CachedBlockOps CachedBlockInstall CachedBlockQueries CachedFormerInstallation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockStatic.
Import BlockInstallation CachedState CachedInvariant.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Record Holds env:Prop:=mkHolds{
  scopes:SourceScopes.Scoped env;
  rules:CachedStoredFrames.RulesScope env;
  rhs:CachedIotaFrames.RhsScope env;
  tables:BlockProjectionScopes.Scoped env
}.
Lemma projections:forall env,Holds env->SourceProjectionFrames.Scoped env.
Proof.
  intros env h n i entry he;destruct(BlockProjectionScopes.projection env(tables env h)n i entry he)as[hf[hl hb]].
  split;[exact hf|exact(FlatConstructorInstallation.bvarBound_guard _ _ hb)].
Qed.
Theorem related:forall env,Holds env->forall mode fuel,
  CachedFramedCalls.Related mode env(CachedExecutable.knot mode(SourceIndex.make env)fuel).
Proof.
  intros;apply CachedKnotSimulation.related;[apply SourceIndex.make_find|apply SourceIndex.make_table|
    apply scopes;assumption|apply rules;assumption|apply rhs;assumption|apply projections;assumption].
Qed.
Theorem formers:forall ops env next raw rec cvs shape,Holds env->
  checkBlockInds ops env raw rec=ret(next,(cvs,shape))->Holds next.
Proof.
  intros ops env next raw rec cvs shape hs hr;constructor.
  - exact(TemporarySyntaxScopes.scopes ops env next raw shape rec cvs hr(scopes env hs)).
  - exact(TemporarySyntaxScopes.rules ops env next raw shape rec cvs hr(rules env hs)).
  - exact(TemporarySyntaxScopes.rhs ops env next raw shape rec cvs hr(rhs env hs)).
  - exact(TemporarySyntaxScopes.table_scopes ops env next raw shape rec cvs hr(tables env hs)).
Qed.
Theorem transition:forall mode cachedFuel env s raw rec q out,Holds env->CSOK mode env s->
  K.checkBlockInds(CachedBlockOps.shared mode cachedFuel(SourceIndex.make env))(SourceIndex.make env)raw rec s=ret(q,out)->
  exists fuel next cvs shape,q=(SourceIndex.make next,(cvs,shape))/\
    checkBlockInds(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env raw rec=ret(next,(cvs,shape))/\
    Holds next/\CSOK mode next(flushed out).
Proof.
  intros mode cachedFuel env s raw rec q out hs hc hr.
  destruct(CachedFormerInstallation.installed mode env(CachedExecutable.knot mode(SourceIndex.make env)cachedFuel)
    (related env hs mode cachedFuel)s raw rec q out hc hr)as[ho[f[next[cvs[shape[hq hf]]]]]].
  exists f,next,cvs,shape;split;[exact hq|split;[exact hf|split]].
  - eapply formers;eassumption.
  - exact(CachedInvariant.flush mode next mode env out ho).
Qed.
End CachedBlockStatic.
Print Assumptions CachedBlockStatic.transition.
