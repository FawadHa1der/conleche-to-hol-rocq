(** Motive range is derived from the actual generated prefix, the accepted
    stored former telescope and the installed former assignment. The graph
    family stays in the former model; constructor-model prefix readings
    are transported only along finite declaration support. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc FlatBlockAccess FlatRecursor TupleTower CurriedFormerInstall
  FormerCheckFacts ClassOwnMetadata ClassMajorFacts BlockHoleFacts BlockParameterValues
  BlockPrefixPositions BlockPrefixBindings PrefixRestoration PrefixParameterValues
  AcceptedFormerDomains InstalledFormerReading AcceptedPrefixParameters GrowingMotiveTyping GeneratedMajorReading
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims
  GrowingStoredRecursorType FrozenBlockRecursor FlatRecursorValue CurriedIndexRecursor MotiveSlotFacts U4Slots.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedMotiveRange.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Range.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(g:ClassGen)(rd:ClassRead)(ms:list TargetMajor)
  (tys:list Expr)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Definition parameters m:=FormerCheckFacts.parameters(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis gen_types:genFormerTys g=tys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret tys.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis coverage:ClassMajorFacts.Coverage k ms.
Hypothesis own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(parameters m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(parameters m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(parameters m)m.
Lemma parameter_count:length(genParams g)=genNumParams g.
Proof. rewrite gen_params,gen_np;exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))). Qed.
Lemma parameter_variables:forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty.
Proof. rewrite gen_params;exact(BlockParameterValues.blockNestCtx_params _ _ _ _ _ context_run). Qed.
Lemma own_shape:forall c m,majorMember(nth c ms defaultMajor)=Some m->
  GeneratedMajorReading.namedFormer g c=EConst(nth m(ctxNames ctx)NAnon)(map LParam(ctxLps ctx)) /\
  majorArgs(nth c(genClasses g)defaultMajor)=genParams g.
Proof.
  intros c m hm;assert(hc:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hm by assumption;discriminate]. }
  pose proof own as ho;rewrite Forall_forall in ho;specialize(ho _ (nth_In ms defaultMajor hc)m hm).
  destruct ho as[hn[hl[ha rest]]];destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hctx[hlps[hnp[hparams _]]]].
  split.
  - unfold GeneratedMajorReading.namedFormer;rewrite gen_classes,hn,hl,hctx,hlps;reflexivity.
  - rewrite gen_classes,gen_params,ha,<-hnp,<-hparams,firstn_all;reflexivity.
Qed.
Lemma named_former:forall c m cv,majorMember(nth c ms defaultMajor)=Some m->m<k->nth_error cvs m=Some cv->forall rho,
  interp cval2 env2 phi rho(GeneratedMajorReading.namedFormer g c)=
  GeneratedMajorReading.former C M H cval1 env1 phi base(parameters m)(ids m)(u phi m)
    (fun ps=>CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
      (HoleMonotonicity.consList ps base)m).
Proof.
  intros c m cv hm hb hcv rho;rewrite(proj1(own_shape c m hm)).
  exact(InstalledFormerReading.constant_read C M H cval0 cval1 cval2 env0 env1 env2 ctx isorts ids data base parameters
    (em_cval_congr model0)growth01 growth12 resolved declared sort_declared indices_declared metadata assignments phi m _
    (nth_error_nth' (ctxNames ctx)NAnon hb)rho).
Qed.
Theorem computed_range:forall c m cv s,majorMember(nth c ms defaultMajor)=Some m->m<k->nth_error cvs m=Some cv->
  motiveSlot rd c=Some s->forall values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  (u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)))->forall i x,
  i ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m->
  x ∈ˢ P.app C M(CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m)i->
  FlatRecursor.motive C M H ids(BlockPrefixBindings.motives(P.pt C M)g values)m i x ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros c m cv s hm hb hcv hs values hv hprop i x hi hx.
  assert(hslot:motiveSlot(mkClassRead(genSlots g)[])c=Some s).
  { rewrite gen_slots;exact hs. }
  pose proof(proj2(own_shape c m hm))as hargs.
  assert(hps:GeneratedMajorReading.parameterValues C M H cval2 env2 phi g c(genNumParams g+s)
    (HoleMonotonicity.consList(firstn(genNumParams g+s)values)base)=firstn(ctxNumParams ctx)values).
  { rewrite <-gen_np;exact(PrefixParameterValues.motive_parameters C M H cval2 env2 phi g pre c s
      prefix_run parameter_count hslot hargs parameter_variables values base hv). }
  pose proof(AcceptedFormerDomains.own_type env2 cvs ms tys former_types c m cv hm hcv)as hty.
  destruct(AcceptedFormerDomains.own_telescope _ _ _ _ _ _ _ block_run _ _ _ context_run _ _ own _ _ _ hm hcv)
    as[sort[hfree[hbound[hnum[hparams hindices]]]]].
  assert(hsc:forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(genNumParams g+s)a).
  { rewrite hargs,gen_params;intros a ha;destruct(PrefixRestoration.parameters_scoped _ _ _ _ _ context_run a ha)as[hf hb'];split;[rewrite gen_np;lia|exact hb']. }
  assert(hparamtype:parameters m=FormerCheckFacts.parameters(ctxNumParams ctx)cv).
  { unfold parameters;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv);reflexivity. }
  assert(hf:fvarRange(nth c(genFormerTys g)defaultExpr)=0)by(rewrite gen_types,hty;exact hfree).
  assert(hb':bvarBound(nth c(genFormerTys g)defaultExpr)=0)by(rewrite gen_types,hty;exact hbound).
  assert(hp:InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=
    Some(parameters m,InductiveBlocks.mkPis(ids m)(ESort sort))).
  { rewrite hargs,parameter_count,gen_np,gen_types,hty,hparamtype,(index_fields m cv hcv);exact hparams. }
  assert(his:InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))(InductiveBlocks.mkPis(ids m)(ESort sort))=Some(ids m,ESort sort)).
  { rewrite gen_classes,(index_fields m cv hcv);exact hindices. }
  destruct(AcceptedPrefixParameters.domains C M H env0 env1 env2 model0 model1 cval2 phi ops growth01 growth12
    rawp p isRec cvs ctx(Env_find env1)holes block_run context_run m cv hcv)as[hpds hids].
  rewrite <-hparamtype in hpds;rewrite <-(index_fields m cv hcv)in hids.
  assert(hfit:HoleMonotonicity.SpineFit cval1 env1 phi base(parameters m)(firstn(ctxNumParams ctx)values)).
  { rewrite hparamtype;pose proof(AcceptedPrefixParameters.parameters C M H env0 env1 env2 model0 model1 cval2 phi ops
      growth01 growth12 rawp p isRec cvs ctx(Env_find env1)holes block_run context_run defeq types
      g pre gen_np gen_params prefix_run m cv hcv base values hv)as hr;rewrite gen_np in hr;exact hr. }
  pose proof(GrowingMotiveTyping.prefix_index_range C M H cval1 cval2 env1 env2 phi g pre c s prefix_run parameter_count hslot
    hsc hf hb' (parameters m)(InductiveBlocks.mkPis(ids m)(ESort sort))(ids m)(ESort sort)hp his hpds hids base values hv
    base(u phi m)(fun ps=>CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList ps base)m)
    (named_former c m cv hm hb hcv _) )as hr.
  cbn zeta in hr;unfold ST in hps;rewrite hps in hr.
  specialize(hr hfit hprop i x hi hx).
  unfold FlatRecursor.motive,BlockPrefixBindings.motives.
  rewrite(BlockPrefixPositions.motive_position k g rd ms m c s gen_classes gen_slots coverage hb hm hs).
  exact hr.
Qed.
Theorem signature:forall c m cv s ty,majorMember(nth c ms defaultMajor)=Some m->m<k->nth_error cvs m=Some cv->
  motiveSlot rd c=Some s->classGenRecTy g c=Some ty->genPrefix g=pre->ConstructorU4Slots.FieldsScoped 0 pre->
  interp cval2 env2 phi base ty=FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m.
Proof.
  intros c m cv s ty hm hb hcv hs hty hpre hsc.
  assert(hslot:motiveSlot(mkClassRead(genSlots g)[])c=Some s)by(rewrite gen_slots;exact hs).
  assert(hpos:genNumParams g+s<length(genPrefix g)).
  { rewrite hpre;destruct(MotiveSlotFacts.prefix_motive g pre c s prefix_run parameter_count hslot)as[z[hz _]];
      apply nth_error_Some;rewrite hz;discriminate. }
  pose proof(proj2(own_shape c m hm))as hargs.
  pose proof(AcceptedFormerDomains.own_type env2 cvs ms tys former_types c m cv hm hcv)as hstored.
  destruct(AcceptedFormerDomains.own_telescope _ _ _ _ _ _ _ block_run _ _ _ context_run _ _ own _ _ _ hm hcv)
    as[sort[hfree[hbound[hnum[hparams hindices]]]]].
  assert(hparamtype:parameters m=FormerCheckFacts.parameters(ctxNumParams ctx)cv).
  { unfold parameters;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv);reflexivity. }
  assert(hf:fvarRange(nth c(genFormerTys g)defaultExpr)=0)by(rewrite gen_types,hstored;exact hfree).
  assert(hb':bvarBound(nth c(genFormerTys g)defaultExpr)=0)by(rewrite gen_types,hstored;exact hbound).
  assert(hp:InductiveBlocks.stripPis(genNumParams g)(nth c(genFormerTys g)defaultExpr)=
    Some(parameters m,InductiveBlocks.mkPis(ids m)(ESort sort))).
  { rewrite gen_np,gen_types,hstored,hparamtype,(index_fields m cv hcv);exact hparams. }
  assert(his:InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))(InductiveBlocks.mkPis(ids m)(ESort sort))=Some(ids m,ESort sort)).
  { rewrite gen_classes,(index_fields m cv hcv);exact hindices. }
  destruct(AcceptedPrefixParameters.domains C M H env0 env1 env2 model0 model1 cval2 phi ops growth01 growth12
    rawp p isRec cvs ctx(Env_find env1)holes block_run context_run m cv hcv)as[hpds hids].
  rewrite <-hparamtype in hpds;rewrite <-(index_fields m cv hcv)in hids.
  pose proof(GrowingStoredRecursorType.signature C M H cval1 cval2 env1 env2 phi g c s ty hty hslot hpos
    ltac:(rewrite hpre;exact hsc)hargs parameter_count parameter_variables hf hb'
    (parameters m)(InductiveBlocks.mkPis(ids m)(ESort sort))(ids m)(ESort sort)hp his hpds hids base(u phi m)
    (fun ps=>CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList ps base)m))as hr.
  assert(hread:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
    interp cval2 env2 phi(HoleMonotonicity.consList values base)(GeneratedMajorReading.namedFormer g c)=
    GeneratedMajorReading.former C M H cval1 env1 phi base(parameters m)(ids m)(u phi m)
      (fun ps=>CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList ps base)m)).
  { intros;exact(named_former c m cv hm hb hcv _). }
  assert(hfit:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
    HoleMonotonicity.SpineFit cval1 env1 phi base(parameters m)(firstn(genNumParams g)values)).
  { intros values hv;rewrite hpre in hv;rewrite hparamtype.
    exact(AcceptedPrefixParameters.parameters C M H env0 env1 env2 model0 model1 cval2 phi ops
      growth01 growth12 rawp p isRec cvs ctx(Env_find env1)holes block_run context_run defeq types
      g pre gen_np gen_params prefix_run m cv hcv base values hv). }
  specialize(hr hread hfit);rewrite hpre,gen_np in hr.
  unfold FrozenBlockRecursor.type,FrozenBlockRecursor.typeAt,FlatRecursorValue.curriedType,CurriedIndexRecursor.type,
    FrozenBlockRecursor.params,FrozenBlockRecursor.motives.
  rewrite(BlockPrefixPositions.motive_position k g rd ms m c s gen_classes gen_slots coverage hb hm hs),gen_np.
  exact hr.
Qed.
End Range.
End AcceptedMotiveRange.
Print Assumptions AcceptedMotiveRange.computed_range.
Print Assumptions AcceptedMotiveRange.signature.
