(** Preserve the value-level unitlike invariant through the actual
    accepted temporary former installation. New members use the constructed
    nullary LFP carrier; old members retain their head value under model
    growth, for arbitrary semantic arguments. No certificate conclusion is
    assumed for the new environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity CoreKnot NestedRootData NestedSemanticData FlatBlockAccess FormerCheckFacts FormerLookupFacts
  AcceptedBlockMetadata AcceptedIndexBounds AcceptedMotiveRange ConstructedFormerStage CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames NestedUnitlikeFormer UnitlikeIndexShape NestedNamedUnitlikeFormer SourceUnitCertificate BlockHoleFacts EnvironmentGrowth TemporarySyntaxScopes BlockProjectionScopes.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructedUnitTypes.
Import BlockInstallation BlockPositivity CoreKnot.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env0 env1:Env)(model0:EnvModel env0)(mode:CheckMode)(fuel:nat)
  (sourceNp:nat)(sourceDecl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(dss:list(list NestedRootData.Datum))(sorts:list(list(list Level)))
  (indexRows:list(list Level)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation data:=(NestedSemanticData.table dss).
Hypothesis shape_run:InductiveBlocks.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp(InductiveBlocks.blockRawRec rawp)=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall phi rho,
  WellDenoted(em_cval model0)env0 phi rho(cv_type cv) /\IsTy(interp(em_cval model0)env0 phi rho(cv_type cv)).
Definition model1:EnvModel env1:=ConstructedFormerStage.model C M H env0 env1 model0 ops rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes
  indexRows data accepted context_run unique types.
Local Abbreviation cval1:=(em_cval model1).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors dss.
Hypothesis scopes0:SourceScopes.Scoped env0.
Hypothesis rules0:CachedStoredFrames.RulesScope env0.
Hypothesis rhs0:CachedIotaFrames.RhsScope env0.
Hypothesis projections0:BlockProjectionScopes.Scoped env0.
Let scopes:=TemporarySyntaxScopes.scopes ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted scopes0.
Let rules:=TemporarySyntaxScopes.rules ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted rules0.
Let rhs:=TemporarySyntaxScopes.rhs ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted rhs0.
Let projections:=TemporarySyntaxScopes.projections ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs accepted projections0.
Hypothesis old_units:SourceUnitCertificate.UnitTypes env0(em_cval model0).
Lemma caps_params:forall m,caps_unitlike(InductiveBlocks.blockCapsAt p m(InductiveBlocks.blockRawRec rawp))=true->
  caps_unitParams(InductiveBlocks.blockCapsAt p m(InductiveBlocks.blockRawRec rawp))=ctxNumParams ctx.
Proof.
  intro m;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b cs]];cbn[caps_unitlike caps_unitParams];intro hu;try discriminate.
  symmetry;exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
Qed.
Theorem installed:SourceUnitCertificate.UnitTypes env1 cval1.
Proof.
  intros name cv caps hc hu hn phi args hlen hty x y hx hy.
  destruct(Name_mem name(ctxNames ctx))eqn:hnew.
  - apply FormerCheckFacts.name_mem_true in hnew;apply In_nth_error in hnew as[m hm].
    pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hnames.
    rewrite <-hnames,nth_error_map in hm;destruct(nth_error cvs m)as[cv'|]eqn:hcv;try discriminate;inversion hm;subst name.
    pose proof(AcceptedBlockMetadata.former_lookup ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes accepted context_run unique m cv' hcv)as hfind.
    rewrite hc in hfind;inversion hfind;subst cv' caps.
    assert(hname:nth_error(ctxNames ctx)m=Some(cv_name cv)).
    { rewrite <-hnames,nth_error_map,hcv;reflexivity. }
    apply(NestedNamedUnitlikeFormer.value C M H env0 env1 model0 mode fuel sourceNp sourceDecl rawp p cvs ctx holes
      ctors dss sorts indexRows shape_run accepted context_run unique types groups_run alignment scopes rules rhs projections
      m(cv_name cv)hname hu phi args).
    + rewrite(caps_params m hu)in hlen;exact hlen.
    + exact hty.
    + exact hx.
    + exact hy.
  - assert(hback:Env_find env1 name=Env_find env0 name).
    { destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ accepted)as[ms[members[cvT[s[qs[h1[h2[h3[h4[h5[h6 he]]]]]]]]]]].
      rewrite he;apply FormerLookupFacts.other;
        rewrite(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run);intro hin;
        apply FormerCheckFacts.name_mem_true in hin;congruence. }
    rewrite hback in hc.
    pose proof(ConstructedFormerStage.growth C M H env0 env1 model0 ops rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes indexRows data
      accepted context_run unique types)as hg.
    pose proof(proj2(EnvironmentGrowth.grows_find_value hg name hc)phi)as hv.
    change(cval1 name phi=em_cval model0 name phi)in hv.
    rewrite hv in hty,hx,hy;exact(old_units name cv caps hc hu hn phi args hlen hty x y hx hy).
Qed.
End Model.
End NestedConstructedUnitTypes.
Print Assumptions NestedConstructedUnitTypes.installed.
