(** Actual temporary source checker syntax services for a full nested
    constructor pass. Raw resolution, name absence, hereditary frames and
    interpreted literal guards are all constructed from earlier invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity CoreKnot CoreReduction
  SourceFrame SourceShiftCalls SourceKnotShift CachedBlockStatic FormerNameFreeWhnf FormerNameFreeInputs
  MemberNameSyntax AcceptedNameContext TemporarySyntaxScopes TemporaryBasisFacts ResolvedReading
  SourceTablePresence SourceInstalledResolution SourceResolveStored SourceResolveSyntax SourceResolveNative
  SourceTemporaryResolve SourceKnotResolution SourceLiteralInputs.
Unset Implicit Arguments.
Module FormerSyntaxServices.
Import BlockInstallation BlockPositivity.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(rec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp rec=ret(env1,(cvs,p)).
Hypothesis context:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis raw:SourceInstalledResolution.Holds env0.
Hypothesis presence:SourceTablePresence.Holds env0.
Hypothesis native:SourceResolveNative.Installed env0.
Hypothesis static:CachedBlockStatic.Holds env0.
Lemma resolution:SourceInstalledResolution.Holds env1.
Proof.
  apply(SourceInstalledResolution.extend env0 env1(AcceptedNameContext.growth _ _ _ _ _ _ _ accepted)raw).
  - exact(SourceTemporaryResolve.stored _ _ _ _ _ _ _ accepted(SourceInstalledResolution.stored env0 raw)).
  - intros name cv mi rp rules found;left;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in found.
    eapply TemporarySyntaxScopes.recursor_back;exact found.
  - intros name i entry found;rewrite(FormerNameFreeInputs.projection_lookup env0 env1
      ltac:(rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted);apply TemporarySyntaxScopes.tables)
      (AcceptedNameContext.growth _ _ _ _ _ _ _ accepted)presence name i)in found;exact found.
Qed.
Lemma native_current:SourceResolveNative.Installed env1.
Proof.
  intros c listed stored a b out result.
  apply(ResolvedReading.constsResolve_extend env0 env1(AcceptedNameContext.growth _ _ _ _ _ _ _ accepted)).
  exact(native c listed(TemporaryBasisFacts.native _ _ _ _ _ _ _ accepted c stored)a b out result).
Qed.
Theorem resolves:forall fuel mode d e nf,opWhnf(CoreKnot.opsAt mode fuel)env1 d e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Proof.
  exact(SourceKnotResolution.whnf env1
    (SourceResolveStored.types env1(SourceInstalledResolution.stored env1 resolution))
    (SourceResolveStored.values env1(SourceInstalledResolution.stored env1 resolution))
    (SourceResolveStored.rules env1(SourceInstalledResolution.stored env1 resolution))
    (SourceInstalledResolution.projections env1 resolution)(SourceInstalledResolution.heads env1 resolution)native_current).
Qed.
Theorem names_free:forall fuel mode d e nf,opWhnf(CoreKnot.opsAt mode fuel)env1 d e=ret nf->
  MemberNameSyntax.occDeep(ctxNames ctx)e=false->MemberNameSyntax.occDeep(ctxNames ctx)nf=false.
Proof. exact(FormerNameFreeWhnf.checked _ _ _ _ _ _ _ _ _ accepted context unique raw presence native). Qed.
Theorem frames:forall fuel mode d e nf,opWhnf(CoreKnot.opsAt mode fuel)env1 d e=ret nf->
  SourceFrame.Frame d e->SourceFrame.Frame d nf.
Proof.
  intros fuel mode d e nf run framed;pose proof(CachedBlockStatic.formers _ _ _ _ _ _ _ static accepted)as next.
  exact(SourceShiftCalls.normal_frames env1(CoreKnot.pureKnot mode fuel)
    (SourceKnotShift.framed env1(CachedBlockStatic.scopes _ next)(CachedBlockStatic.rhs _ next)(CachedBlockStatic.projections _ next)fuel mode)
    d e nf framed run).
Qed.
End Accepted.
End FormerSyntaxServices.
Print Assumptions FormerSyntaxServices.resolves.
Print Assumptions FormerSyntaxServices.frames.
