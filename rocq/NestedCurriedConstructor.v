(** Curried values for full nested constructors inhabit the complete
    original declaration types. Parameter comparison and named former
    applications remain explicit here and are discharged by the accepted
    batch bridge; no carrier or constructor-membership law is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping CoreKnot FormerCheckFacts HoleMono HoleFrame HoleAcc
  CtorReturn CtorCheckFacts FlatConstructorInstall ParameterReading DeclaredCrestReading BlockParameterValues
  FormerReplacementReading EnvironmentGrowth SourceKnot SourceSignedContext SourceClaims
  NestedRootData NestedSemanticData NestedConstructorOutputs NestedAcceptedConstructor NestedValueRepresentation
  CurriedConstructorInstall InductiveValues.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCurriedConstructor.
Import BlockInstallation BlockPositivity CoreKnot OpenTyping.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(mode:CheckMode)(fuel:nat)
  (np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum))(base:nat->V)(u:nat->nat).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation w:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation carrierAt:=(NestedValueRepresentation.carrier C M H cval1 env1 phi ctx w u ids data).
Local Abbreviation frameAt:=(NestedValueRepresentation.frame C M H cval1 env1 phi ctx w u ids data).
Local Abbreviation constructorAt:=(NestedValueRepresentation.constructor C M H cval1 env1 phi ctx w u ids data).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv)/\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis foundation:SourceSignedContext.Holds C M H env1 cval1 ctx.
Hypothesis calls:forall f,SourceKnot.Sound env1 model1 phi(pureKnot mode f).
Theorem typed:forall cv nf cvTa c m j sort prop large cv' fieldSorts d pds body,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->nth_error(nth m data[])j=Some d->
  checkSumCtor ops env1 env1 c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa=ret(cv',fieldSorts)->
  NestedRootData.Matches ops env1 ctx holes(cv,nf)d->
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body)->WellDenoted cval1 env1 phi base(cv_type cv)->
  (forall xs,HoleMonotonicity.SpineFit cval1 env1 phi base pds xs->forall q cvq,nth_error cvs q=Some cvq->
    HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cvq)xs)->
  (forall xs,HoleMonotonicity.SpineFit cval1 env1 phi base pds xs->
    FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
      (frameAt(HoleMonotonicity.consList xs base)))->
  P.mem C(CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx w u ids(NestedSemanticData.table data)base pds m j)
    (interp cval1 env1 phi base(cv_type cv)).
Proof.
  intros cv nf cvTa c m j sort prop large cv' fieldSorts d pds body levels member found check matching strip denoted common applications.
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[param_count rebuilt].
  destruct(ConstructorCheckFacts.checkSumCtor_return ops env1 env1 c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa cv' fieldSorts check)
    as[env_same[header rest]].
  destruct(FlatConstructorInstallation.checkConstantVal_scope ops env1 cv header)as[free closed].
  destruct(ParameterTelescopeReading.stripPis_bounds(ctxNumParams ctx)(cv_type cv)pds body strip 0 0 ltac:(lia)ltac:(lia))as[body_free body_bound].
  rewrite <-rebuilt in denoted|-*;rewrite NestedValueRepresentation.curried_equal.
  apply(InductiveValues.holeFam_mem_type C M H cval1 env1 phi pds base body _ denoted).
  intros xs fitted;pose proof(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi pds base xs fitted)as count.
  assert(value:P.mem C(constructorAt(HoleMonotonicity.consList xs base)m j)
    (interp cval1 env1 phi(HoleMonotonicity.consList
      (map(fun a=>interp cval1 env1 phi(frameAt(HoleMonotonicity.consList xs base))(readAt(hiAt ctx 0)a))(ctxParams ctx))
      (frameAt(HoleMonotonicity.consList xs base)))body)).
  { eapply NestedAcceptedConstructor.accepted_declared with(env0:=env0)(model0:=model0)(mode:=mode)(fuel:=fuel)(np:=np)(decl:=decl)
      (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(ctors:=ctors)(sorts:=sorts)(holes:=holes)(d:=d)(cv:=cv)(nf:=nf)(cvTa:=cvTa)
      (c:=c)(sort:=sort)(prop:=prop)(large:=large)(cv':=cv')(fieldSorts:=fieldSorts)(pds:=pds);try eassumption.
    - exact(common xs fitted).
    - exact(applications xs fitted). }
  pose proof(BlockParameterValues.actual_params C M H cval1 env1 phi p cvs(Env_find env1)ctx holes context_run u ids base xs
    (carrierAt(HoleMonotonicity.consList xs base))ltac:(lia))as parameters.
  change(map(fun a=>interp cval1 env1 phi(frameAt(HoleMonotonicity.consList xs base))(readAt(hiAt ctx 0)a))(ctxParams ctx)=xs)in parameters.
  rewrite parameters in value.
  assert(body_read:interp cval1 env1 phi(HoleMonotonicity.consList xs(frameAt(HoleMonotonicity.consList xs base)))body=
    interp cval1 env1 phi(HoleMonotonicity.consList xs base)body).
  { apply(DeclaredConstructorReading.interp_range_ext cval1 env1 phi body(ctxNumParams ctx));[lia|].
    intros i bound;apply ConstructorReturnReading.consList_low;lia. }
  rewrite body_read in value;exact value.
Qed.
End Accepted.
End NestedCurriedConstructor.
Print Assumptions NestedCurriedConstructor.typed.
