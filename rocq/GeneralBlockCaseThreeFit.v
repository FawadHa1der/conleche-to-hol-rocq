(** The executed case-three level certificate identifies both actual
    constructor and former heads with their retained recursor valuation.
    Agreement is required only on declared universe names. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecCheck BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  SourceFlatPassWitness GeneralBlockConstruction GeneralBlockReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  GeneralConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceEtaValues SourceEtaInvariant NullaryValueEta
  GeneralBlockEtaTargets GeneralStructurePayload GeneralBlockConstructorReading SourceEtaRows SourceTelescopeExtension
  SourceStructureReconstruction FittedParameterEquality CtorReturn SourceComparisonValues
  GeneralBlockRecursorConstruction SourceRecursorWitness SourcePrefixConditions BlockRecursor FlatTeleAcc TupleTower
  GeneralBlockPrefixReading GeneralBlockRecursorRuns GeneralBlockRuleSupport GeneralBlockCheckedRecursors
  SourceInstantiatedRuleContract SourceCertifiedInstalledRule ResolvedBlockValues GeneratedRecursorLevels FrozenBlockRecursor
  RecursiveMinor BlockPrefixPositions GeneratedSlotModel GeneratedSlotList SignatureReading BareRecursorModel SourceScopes.
From ConLeche Require Import GeneralBlockCallFit GeneralBlockCarrierFacts GeneralBlockRuleSelection
  GeneralBlockGraphRule SourceRuntimeArguments SourcePreparedRuleContext SourceConstants SourceComparisonValues
  SourceSpines SourceFrame SourceContext StoredRhsScopeInstall CachedStoredFrames OpenSyntaxFacts.
From ConLeche Require Import SourceConstructorInjection GeneralBlockConstructorReading GeneralBlockCaseThreeHeads PlainCaseThreeGraphFit AcceptedPrefixParameters AcceptedParameterFit FrozenBlockParameters ConstructorParameterFit IotaExecution SourceIotaCertificates PlainFireUniverse SourceDeclaredValueAgreement SourceLevelSupport GeneralBlockRuntimeHead.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockCaseThreeFit.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Lemma combine_left:forall A B(xs:list A)(ys:list B),length xs=length ys->map fst(combine xs ys)=xs.
Proof.
  intros A B xs;induction xs;intros[|y ys]h;cbn[length]in h;try discriminate;[reflexivity|].
  cbn[combine map fst];f_equal;apply IHxs;lia.
Qed.
Section Eta.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition equal:=GeneralBlockConstruction.equal_first C M H env old ops rawp q out result.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Variable witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation middle:=(GeneralBlockConstruction.middle C M H env old ops rawp q out result).
Local Abbreviation g:=(GeneralBlockRecursorConstruction.generator C M H env old ops rawp q out result decl witness).
Local Abbreviation pre:=(GeneralBlockRecursorConstruction.prefix C M H env old ops rawp q out result decl witness).
Local Definition recfacts:=GeneralBlockRecursorConstruction.facts C M H env old ops rawp q out result decl witness.
Local Definition growth12:=GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Lemma gen_params:genParams g=ctxParams ctx.
Proof. exact(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma gen_np:genNumParams g=ctxNumParams ctx.
Proof.
  rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts).
  exact(eq_sym(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts)).
Qed.
Lemma prefix_run:prefixBinders g=Some pre.
Proof. exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Local Definition defeq0 phi:=SourceServices.defeq env old(CoreKnot.pureKnot mode fuel)calls0 phi.
Local Definition ctor_runs:=GeneralBlockReadings.ctor_runs C M H env old mode fuel rawp q out result.
Local Definition levels:=GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape.
Hypothesis pass:checkBlockPass ops env rawp isRec=ret q.
Hypothesis rhs_checked:GeneralBlockCheckedRecursors.Holds C M H env old ops rawp q out result decl witness.
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Local Abbreviation gens:=(GeneralBlockRecursorConstruction.signatures C M H env old ops rawp q out result decl witness).
Local Abbreviation sss:=(GeneralBlockRecursorConstruction.slot_rows C M H env old ops rawp q out result decl witness).
Local Abbreviation slots:=(fun m j=>nth j(nth m sss[])[]).
Local Abbreviation env3:=(BlockRecursors.consBlockRecsT(Env_find env2)p 0 entries env2).
Local Abbreviation model3:=(GeneralBlockRecursorConstruction.recursor_model C M H env old ops rawp q out result decl witness).
Local Abbreviation envR:=(GeneratedRecursorCheck.classFeR p(genClasses g)gens(readClasses(passReading q))env2).
Local Definition recgrow:=GeneralBlockRecursorConstruction.recursor_growth C M H env old ops rawp q out result decl witness.
Local Definition assigned:=GeneralBlockRecursorConstruction.assigned C M H env old ops rawp q out result decl witness.
Local Definition check_members:=(combine(InductiveBlocks.bs_members p)cvs).
Lemma members_shape:map fst check_members=InductiveBlocks.bs_members p.
Proof.
  unfold check_members;apply combine_left.
  pose proof(f_equal (@length Name)(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run))as hn.
  rewrite length_map in hn.
  pose proof(f_equal (@length Name)(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))as he.
  unfold InductiveBlocks.memberNames in he;rewrite length_map in he;lia.
Qed.
Local Abbreviation params values:=(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base).
Local Abbreviation carrier phi values:=(FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values).
Local Abbreviation frame phi values:=(MemberHoleFrames.frame C M H cval env1 phi k(u phi)ids(params values)).
Theorem fitted:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall i rcv major rhss m,nth_error entries i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  forall rule j ctor nf recorded datum sorts,
  nth_error ctors m=Some(nth m ctors[])->nth_error(nth m ctors[])j=Some(ctor,nf)->
  nth_error(data m)j=Some datum->ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded datum->
  checkSumCtor ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor nf(nth m cvs InductiveBlocks.defaultCV)=ret(ctor,sorts)->
  Env_find env1(nth m(ctxNames ctx)NAnon)=Some(CIInd(nth m cvs InductiveBlocks.defaultCV)(InductiveBlocks.blockCapsAt p m isRec))->
  rr_fire rule=FirePlain->rr_ctorParams rule=ctxNumParams ctx->
  forall theta runmode runops dep us ctorUs args margs gamma rho,
  verifiedChecks runmode=true->length us=length(cv_lparams rcv)->length ctorUs=length(cv_lparams ctor)->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)args(InductiveBlocks.rulePrefixAt p i)))=true->
  IotaExecution.fireCheck runmode runops next dep rcv(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
    rule ctor us ctorUs args margs=ret true->
  (forall e T,opInfer runops next dep e=ret T->SourceClaims.Full next model theta dep e T)->
  (forall a b,opDefEq runops next dep a b=ret true->SourceClaims.DefEq next model theta dep a b)->
  length gamma=dep->Sat(em_cval model)next theta gamma rho->
  Forall(SourceComparisonValues.Ready next model theta dep gamma rho)args->
  Forall(SourceIotaCertificates.Good next model theta dep gamma rho)margs->
  length margs=ctxNumParams ctx+nf->InductiveBlocks.majorIdxAt p i<=length args->
  let phi:=Level_substFn theta(cv_lparams rcv)us in
  let vals:=fun es=>map(fun a=>interp(em_cval model)next theta rho(readAt dep a))es in
  let values:=vals(firstn(InductiveBlocks.rulePrefixAt p i)args)in
  let is:=vals(skipn(InductiveBlocks.rulePrefixAt p i)(firstn(InductiveBlocks.majorIdxAt p i)args))in
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval env1 phi(params values)(ids m)is->
  let xs:=skipn(ctxNumParams ctx)(vals margs)in
  ConstructorDecoding.Fit C M H cval env1 phi(u phi)(frame phi values)
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)(carrier phi values)
      m(TupleTowers.tupW C M(u phi m)is)j xs /\
  IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M(carrier phi values m)(TupleTowers.tupW C M(u phi m)is) /\
  WellDenoted(em_cval model)next theta rho(readAt dep(mkAppN(EConst(cv_name ctor)ctorUs)margs)) /\
  interp(em_cval model)next theta rho(readAt dep(mkAppN(EConst(cv_name ctor)ctorUs)margs))=IndexedConstructors.injection C M(w phi)j xs.
Proof.
  intros next model extension i rcv major rhss m he hm hb rule j ctor nf recorded datum sorts hcs hrow hd hdatum hcheck hformerExact hplain hnp
    theta runmode runops dep us ctorUs args margs gamma rho hmode hu hcu hcase hfire hif heq hdepth hsat ha hma hlen hmi
    phi vals values is hv his xs.
  assert(hcv:m<length cvs).
  { pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)as hn;rewrite <-hn,length_map in hb;exact hb. }
  assert(hcvs:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV))by(apply nth_error_nth';exact hcv).
  assert(hall:In(ctor,nf)(concat ctors))by(apply in_concat;exists(nth m ctors[]);split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hrow)]).
  assert(hls:cv_lparams ctor=ctxLps ctx).
  { eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  destruct(GeneralBlockRecursorRuns.layout C M H env old ops decl rawp q out result witness pass i rcv major rhss m he hm hb)
    as[hp[hidx rest]].
  assert(hparamBound:ctxNumParams ctx<=InductiveBlocks.rulePrefixAt p i).
  { rewrite hp;pose proof prefix_run as hpre;unfold prefixBinders in hpre.
    destruct(optionMapM _ _)as[ds|];try discriminate;injection hpre as hpre;rewrite <-hpre.
    rewrite length_app,length_map;rewrite gen_params;pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))as hl;lia. }
  assert(hparamsEq:firstn(ctxNumParams ctx)(vals args)=firstn(ctxNumParams ctx)values).
  { unfold values,vals;rewrite !firstn_map,firstn_firstn,Nat.min_l by exact hparamBound;reflexivity. }
  assert(hparams:HoleMonotonicity.SpineFit cval env1 phi base(pds m)(firstn(ctxNumParams ctx)values)).
  { unfold AcceptedMotiveRange.parameters.
    eapply SourcePrefixConditions.parameters with(env0:=env)(env2:=env2)(model0:=old)(cval2:=em_cval middle)
      (ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g)(pre:=pre).
    all:first[eassumption|exact growth|exact growth12|exact block_run|exact context_run|exact(defeq0 phi)|exact(types0 phi)|
      exact gen_np|exact gen_params|exact prefix_run]. }
  assert(ext1:SourceModelExtension.Holds env1 cval next(em_cval model)).
  { eapply SourceModelExtension.trans;[exact(GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result)|exact extension]. }
  destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run m _ hcvs)as[ms[s htele]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ htele))))as hchecked.
  pose proof(SourceDeclaration.checked_scope _ _ _ hchecked)as hscope.
  assert(hname:nth_error(ctxNames ctx)m=Some(nth m(ctxNames ctx)NAnon))by(apply nth_error_nth';exact hb).
  assert(htyped:forall r,WellDenoted cval env1 phi r(cv_type(nth m cvs InductiveBlocks.defaultCV)) /\
    IsTy(interp cval env1 phi r(cv_type(nth m cvs InductiveBlocks.defaultCV)))).
  { intro r;exact(SourceLevelSupport.raw_type env1 first _ _ hformerExact hscope phi r). }
  assert(hnpRaw:ctxNumParams ctx=InductiveBlocks.bs_nP rawp).
  { rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
    exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))). }
  assert(hpstrip:InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type(nth m cvs InductiveBlocks.defaultCV))=
    Some(pds m,InductiveBlocks.mkPis(ids m)(ESort s))).
  { unfold AcceptedMotiveRange.parameters;rewrite hnpRaw;exact(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ htele). }
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)as hcstrip.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)
    as[_[_[allfields[leaf[pfvs[ptail[tfvs[ttail[fvs[rest0[hs more]]]]]]]]]]].
  assert(hnf:nf<=length(fst(InductiveBlocks.piBinders(ConstructorGroupFacts.parameterBody(ctxNumParams ctx)ctor)))).
  { pose proof(ConstructorGroupFacts.stripPis_piBinders _ _ _ _ hs)as ha0.
    pose proof(ConstructorGroupFacts.stripPis_piBinders _ _ _ _ hcstrip)as ha1.
    pose proof(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hs))as hl0.
    pose proof(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hcstrip))as hl1.
    apply(f_equal (@length Expr))in ha0,ha1;rewrite length_app in ha0,ha1;lia. }
  pose proof(ConstructorGroupFacts.stripPis_prefix nf(ConstructorGroupFacts.parameterBody(ctxNumParams ctx)ctor)hnf)as hfstrip.
  assert(hconstructorParams:HoleMonotonicity.SpineFit cval env1 phi base
    (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)(firstn(ctxNumParams ctx)values)).
  { apply(proj2(ConstructorParameterFit.constructor_fit env1 first phi ops(equal phi)(types1 phi)
      env1 _ _ _ _ _ _ _ ctor nf _ ctor sorts(pds m)_ _ _ hcheck(proj1(proj2 hscope))(proj2(proj2 hscope))
      htyped hpstrip hcstrip base _));exact hparams. }
  assert(happs:FormerReplacementReading.FormerApplications cval env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (MemberHoleFrames.frame C M H cval env1 phi k(u phi)ids(params values)(carrier phi values))).
  { eapply GeneralBlockReadings.former_apps with(sourceNp:=sourceNp)(decl:=decl)(cv:=ctor)(nf:=nf);eassumption. }
  assert(hann:SourceFramedReading.On env1 first phi
    (MemberHoleFrames.accRel C M H cval env1 phi(w phi)k(u phi)ids(params values))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest datum)).
  { eapply GeneralBlockPrefixReading.annotated with(sourceNp:=sourceNp)(decl:=decl)(witness:=witness);try eassumption;exact(nth_error_In _ _ hd). }
  destruct(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result m _ hcs j ctor nf hrow)as[hc assignedCtor].
  assert(hcNext:Env_find next(cv_name ctor)=Some(CICtor ctor(ctxNumParams ctx)nf)).
  { eapply SourceModelExtension.lookup;[exact(SourceModelExtension.trans _ _ _ _ _ _
      (GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)extension)|exact hc]. }
  pose proof(GeneralBlockRuntimeHead.levels C M H env old ops rawp q out result decl witness i rcv major rhss he)as hrec.
  assert(hnames:forall n,In n(cv_lparams ctor)->In n(cv_lparams rcv)).
  { intros n hin;rewrite hls in hin;rewrite hrec.
    rewrite(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))in hin.
    unfold GeneratedRecursorLevels.params;destruct(InductiveBlocks.bs_large p);[right;exact hin|exact hin]. }
  destruct(GeneralBlockCaseThreeHeads.heads C M H env old mode fuel sourceNp decl rawp q out result
    shape old_installed resolution verified accepted witness next model extension i rcv major rhss m he hm hb
    rule j ctor nf hcs hrow hplain theta runmode runops dep us ctorUs args margs hmode hu ltac:(rewrite <-hls;exact hcu)hcase hfire)
    as[headFormer headCtor].
  unfold FrozenBlockRecursor.carrier,FrozenBlockRecursor.params in happs.
  rewrite <-hparamsEq in hann,happs,hparams,his.
  pose proof(PlainCaseThreeGraphFit.checked C M H env1 first ops ctx(w phi)(u phi)ids data base next model theta runops dep gamma rho rcv us args
    ext1(equal phi)types1(normal phi)hif heq p cvs holes context_run env1(nth m(ctxNames ctx)NAnon)m(length(ids m))
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor nf(nth m cvs InductiveBlocks.defaultCV)ctor sorts recorded datum j
    hcheck hls hb(ConstructorBatchFacts.findNameIdx_nth _ unique m hb)hd hdatum
    hann happs(proj1(proj2 hscope))(proj2(proj2 hscope))htyped
    (pds m)_ _ _ _ _ (ESort s)hpstrip hcstrip hfstrip(AcceptedParameterFit.strip_mkPis(ids m)(ESort s))
    hparams runmode(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)rule(cv_name ctor)ctorUs margs
    hmode hplain hnp hcase hfire hcNext hcu hu hnames hdepth hsat ha hma hlen ltac:(rewrite hp,hidx;lia)hmi headFormer headCtor
    his)as hresult.
  set(target:=fun ps:list V=>
    let fam:=AcceptedInductiveValues.carrier C M H cval env1 phi ctx(w phi)(u phi)ids(HoleMonotonicity.consList ps base)data in
    ConstructorDecoding.Fit C M H cval env1 phi(u phi)
      (MemberHoleFrames.frame C M H cval env1 phi k(u phi)ids(HoleMonotonicity.consList ps base))
      (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)fam
      m(TupleTowers.tupW C M(u phi m)is)j xs /\
    IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M(fam m)(TupleTowers.tupW C M(u phi m)is) /\
    WellDenoted(em_cval model)next theta rho(readAt dep(mkAppN(EConst(cv_name ctor)ctorUs)margs)) /\
    interp(em_cval model)next theta rho(readAt dep(mkAppN(EConst(cv_name ctor)ctorUs)margs))=IndexedConstructors.injection C M(w phi)j xs).
  assert(htarget:target(firstn(ctxNumParams ctx)(vals args)))by exact hresult.
  exact(eq_ind _ target htarget _ hparamsEq).
Qed.
End Eta.
End GeneralBlockCaseThreeFit.
Print Assumptions GeneralBlockCaseThreeFit.fitted.
