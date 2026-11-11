(** Unitlike type applications in the actually constructed temporary
    former model are subsingletons. Constant lookup, universe substitution
    and value assignment are taken from the accepted named installer, so
    no separate former-value equation is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity CoreKnot NestedRootData NestedSemanticData FlatBlockAccess FormerCheckFacts FormerLookupFacts
  AcceptedBlockMetadata AcceptedIndexBounds AcceptedMotiveRange ConstructedFormerStage CurriedFormerInstall
  SourceScopes SourceProjectionFrames CachedStoredFrames CachedIotaFrames NestedUnitlikeFormer UnitlikeIndexShape.
Import ListNotations.
Unset Implicit Arguments.
Module NestedNamedUnitlikeFormer.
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
Hypothesis scopes:SourceScopes.Scoped env1.
Hypothesis rules:CachedStoredFrames.RulesScope env1.
Hypothesis rhs:CachedIotaFrames.RhsScope env1.
Hypothesis projections:SourceProjectionFrames.Scoped env1.
Theorem value:forall m name,nth_error(ctxNames ctx)m=Some name->caps_unitlike(InductiveBlocks.blockCapsAt p m(InductiveBlocks.blockRawRec rawp))=true->
  forall phi args,length args=ctxNumParams ctx->IsTy(SpineModel.apps(cval1 name phi)args)->
  forall x y,x ∈ SpineModel.apps(cval1 name phi)args->y ∈ SpineModel.apps(cval1 name phi)args->x=y.
Proof.
  intros m name hm hu phi args hlen hty x y hx hy.
  assert(hmk:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hm;discriminate).
  pose proof(ConstructedFormerStage.assignments C M H env0 env1 model0 ops rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes indexRows data
    accepted context_run unique types m name hm)as hassign.
  rewrite hassign in hty,hx,hy.
  eapply(NestedUnitlikeFormer.saturated C M H(em_cval model0)env0 env1 env0 _ mode fuel sourceNp sourceDecl rawp p cvs ctx holes
    ctors dss sorts _ _ shape_run accepted context_run unique groups_run alignment scopes rules rhs projections m hmk hu
    (fun _:nat=>P.empty C M)(ConstructedFormerStage.parameters cvs ctx m)args).
  - unfold ConstructedFormerStage.parameters,AcceptedMotiveRange.parameters.
    rewrite(UnitlikeIndexShape.parameters_length ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes accepted context_run m hmk);exact hlen.
  - exact hty.
  - exact hx.
  - exact hy.
Qed.
Theorem application:forall m name,nth_error(ctxNames ctx)m=Some name->caps_unitlike(InductiveBlocks.blockCapsAt p m(InductiveBlocks.blockRawRec rawp))=true->
  forall phi rho us args,length args=ctxNumParams ctx->IsTy(interp cval1 env1 phi rho(mkAppN(EConst name us)args))->
  forall x y,x ∈ interp cval1 env1 phi rho(mkAppN(EConst name us)args)->
    y ∈ interp cval1 env1 phi rho(mkAppN(EConst name us)args)->x=y.
Proof.
  intros m name hm hu phi rho us args hlen hty x y hx hy.
  assert(hmk:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hm;discriminate).
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hnames.
  assert(hmc:m<length cvs)by(rewrite <-hnames,length_map in hmk;exact hmk).
  pose proof(nth_error_nth' cvs InductiveBlocks.defaultCV hmc)as hcv.
  assert(hname:cv_name(nth m cvs InductiveBlocks.defaultCV)=name).
  { rewrite <-hnames,nth_error_map,hcv in hm;inversion hm;reflexivity. }
  pose proof(AcceptedBlockMetadata.former_lookup ops env0 env1 rawp p(InductiveBlocks.blockRawRec rawp)cvs ctx holes accepted context_run unique m _ hcv)as hfind.
  rewrite hname in hfind.
  rewrite SpineModel.interp_apps in hty,hx,hy;cbn[interp]in hty,hx,hy;rewrite hfind in hty,hx,hy;cbn[toConstantVal]in hty,hx,hy.
  eapply(value m name hm hu _ (map(interp cval1 env1 phi rho)args) ltac:(rewrite length_map;exact hlen)hty);eassumption.
Qed.
End Model.
End NestedNamedUnitlikeFormer.
Print Assumptions NestedNamedUnitlikeFormer.application.
