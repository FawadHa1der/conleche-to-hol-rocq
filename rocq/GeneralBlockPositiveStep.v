(** Actual positive-payload source reduction for an own-member rule.
    The original major's carrier membership excludes both off-domain
    values. Preparation then gives its exact constructor injection even
    when the constructor and recursor instances use different parameters
    or universe arguments. The retained graph supplies the stored RHS. *)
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
From ConLeche Require Import SourceConstructorInjection GeneralBlockConstructorReading SourceIotaCertificates NonpointRuleSource.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockPositiveStep.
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
Theorem reduction:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall theta i rcv major rhss m us dep e prepared rule ctorUs,
  nth_error entries i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  In rule(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)->
  Level_eval(Level_substFn theta(GeneratedRecursorLevels.params p)us)(ctxSort ctx)<>0->
  getAppFn e=EConst(cv_name rcv)us->length(getAppArgs e)=InductiveBlocks.majorIdxAt p i+1->
  length us=length(cv_lparams rcv)->
  SourceClaims.Red next model theta dep(nth(InductiveBlocks.majorIdxAt p i)(getAppArgs e)(EBVar 0))prepared->
  getAppFn prepared=EConst(rr_ctor rule)ctorUs->length(getAppArgs prepared)=rr_ctorParams rule+rr_nfields rule->
  SourceClaims.Red next model theta dep e
    (mkAppN(instantiateLevels(cv_lparams rcv)us(rr_rhs rule))
      (firstn(InductiveBlocks.rulePrefixAt p i)(getAppArgs e)++skipn(rr_ctorParams rule)(getAppArgs prepared))).
Proof.
  intros next model extension theta i rcv major rhss m us dep e prepared rule ctorUs he hm hb hr hpos hh hn hu red hprepared hargs.
  destruct(GeneralBlockRuleSelection.source C M H env old mode fuel decl rawp q out result accepted witness pass
    i rcv major rhss m he hm hb rule hr)as(j&ctor&nf&rhs&recorded&datum&sorts&selected).
  destruct selected as(hj&hctor&hrow&hd&hdatum&hcheck&hlookup&hformer&hrhs&hname&hnf&hnp&hrhsEq&hplain&hK).
  pose proof(StoredRhsScopeInstall.entry _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)
    i rcv major rhss he(Env_find env2)(InductiveBlocks.rulePrefixAt p i))as hscope.
  destruct(proj1(Forall_forall _ _)hscope rule hr)as[hclosed hbound].
  set(inst:=instantiateLevels(cv_lparams rcv)us(rr_rhs rule)).
  assert(hinst:hasFvar inst=false)by(unfold inst;rewrite CachedStoredFrames.levels_fvar;exact hclosed).
  assert(hinstb:BlockPositivity.bvarBound inst=0)by(unfold inst;rewrite CachedStoredFrames.levels_bound;exact hbound).
  intros frameE.
  destruct(SourcePreparedRuleContext.reduct_frame next model theta dep e(InductiveBlocks.majorIdxAt p i)prepared inst
    (InductiveBlocks.rulePrefixAt p i)(rr_ctorParams rule)hn red hinst hinstb frameE)as[frameOut leavesOut].
  split;[exact frameOut|split;[exact leavesOut|]].
  intros gamma rho hc hsat hg hw hne.
  set(phi:=Level_substFn theta(GeneratedRecursorLevels.params p)us).
  set(value:=fun a=>interp(em_cval model)next theta rho(readAt dep a)).
  set(values:=map value(firstn(InductiveBlocks.rulePrefixAt p i)(getAppArgs e))).
  set(is:=map value(skipn(InductiveBlocks.rulePrefixAt p i)(firstn(InductiveBlocks.majorIdxAt p i)(getAppArgs e)))).
  set(x:=value(nth(InductiveBlocks.majorIdxAt p i)(getAppArgs e)(EBVar 0))).
  set(xs:=skipn(ctxNumParams ctx)(map value(getAppArgs prepared))).
  assert(hfits:
    HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values /\
    HoleMonotonicity.SpineFit cval env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is /\
    x ∈ˢ P.app C M(FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values m)
      (TupleTowers.tupW C M(u phi m)is)).
  { eapply GeneralBlockCallFit.call with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
      (i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)(e:=e)(us:=us)(dep:=dep)(rho:=rho);eassumption. }
  destruct hfits as[hv[his hmem]].
  assert(hproper:x<>P.empty C M /\x<>P.pt C M).
  { eapply GeneralBlockCarrierFacts.positive with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness);eassumption. }
  pose proof(SourceComparisonValues.args next model theta dep gamma rho e(conj(conj frameE(conj hc hg))hw))as hready.
  assert(hmajorIn:In(nth(InductiveBlocks.majorIdxAt p i)(getAppArgs e)(EBVar 0))(getAppArgs e))by(apply nth_In;lia).
  pose proof(proj1(Forall_forall _ _)hready _ hmajorIn)as[[hfm[hcm hgm]]hwm].
  destruct(proj2(proj2(red hfm))gamma rho hcm hsat hgm hwm(proj2 hproper))as[hwp heval].
  change(x=interp(em_cval model)next theta rho(readAt dep prepared))in heval.
  assert(hgp:SourceIotaCertificates.Good next model theta dep gamma rho prepared).
  { exact(SourcePreparedRuleContext.good next model theta dep _ _ red gamma rho(conj hfm(conj hcm hgm))). }
  assert(ext2:SourceModelExtension.Holds env2(em_cval middle)next(em_cval model)).
  { exact(SourceModelExtension.trans _ _ _ _ _ _(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)extension). }
  pose proof(SourceModelExtension.lookup _ _ _ _ ext2 _ _ hlookup)as hcNext.
  rewrite hname in hprepared.
  assert(ctorArity:length ctorUs=length(cv_lparams ctor)).
  { pose proof hwp as hcall;rewrite <-(mkAppN_getApp prepared),SourceSpines.reading,hprepared in hcall.
    destruct(SpineModel.wellDenoted_spine_inv(em_cval model)next theta _ _ _ hcall)as[hhead rest].
    destruct hhead as[ci[hfind hlen]];rewrite hcNext in hfind;inversion hfind;subst ci;exact hlen. }
  assert(hcs:nth_error ctors m=Some(nth m ctors[])).
  { apply nth_error_nth';rewrite(GeneralBlockRecursorRuns.ctor_count C M H env old ops rawp q out result);exact hb. }
  assert(hall:In(ctor,nf)(concat ctors))by(apply in_concat;exists(nth m ctors[]);split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hrow)]).
  assert(hls:cv_lparams ctor=ctxLps ctx).
  { eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  assert(ctorArityCtx:length ctorUs=length(ctxLps ctx))by(now rewrite <-hls).
  pose proof(GeneralConstructedFields.arities C M H env old ops rawp q out result m _ hcs j ctor nf hrow)as[hplen hflen].
  assert(hhead:SourceProjectionTypes.head(em_cval model)next theta(cv_name ctor)ctorUs=
    let psi:=UniverseCompare.substFn theta(ctxLps ctx)ctorUs in
    CurriedConstructorInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base
      (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m j).
  { pose proof(SourceModelExtension.lookup _ _ _ _(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)_ _ hlookup)as hcOut.
    rewrite(SourceProjectionInvariant.head out(em_cval final)next(em_cval model)extension _ _ hcOut theta ctorUs).
    eapply GeneralBlockConstructorReading.head with(sourceNp:=sourceNp)(decl:=decl)(result:=result);eassumption. }
  assert(hvalue:interp(em_cval model)next theta rho(readAt dep prepared)=IndexedConstructors.injection C M(w phi)j xs).
  { eapply SourceConstructorInjection.positive with(phi:=UniverseCompare.substFn theta(ctxLps ctx)ctorUs)
      (cval:=cval)(env:=env1)(ctx:=ctx)(w:=w(UniverseCompare.substFn theta(ctxLps ctx)ctorUs))
      (u:=u(UniverseCompare.substFn theta(ctxLps ctx)ctorUs))(ids:=ids)(data:=data)(base:=base)
      (pds:=FormerCheckFacts.parameters(ctxNumParams ctx)ctor)(name:=cv_name ctor)(us:=ctorUs)(nf:=nf)
      (m:=m)(np:=ctxNumParams ctx).
    - exact hprepared.
    - rewrite hnp,hnf in hargs;exact hargs.
    - exact hplen.
    - exact hflen.
    - exact hhead.
    - exact hpos.
    - change(interp(em_cval model)next theta rho(readAt dep prepared)<>P.empty C M).
      rewrite <-heval;exact(proj1 hproper).
    - change(interp(em_cval model)next theta rho(readAt dep prepared)<>P.pt C M).
      rewrite <-heval;exact(proj2 hproper). }
  assert(hinjection:IndexedConstructors.injection C M(w phi)j xs ∈ˢ
    P.app C M(FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values m)
      (TupleTowers.tupW C M(u phi m)is)).
  { rewrite <-hvalue,<-heval;exact hmem. }
  assert(hfit:ConstructorDecoding.Fit C M H cval env1 phi(u phi)
      (MemberHoleFrames.frame C M H cval env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
      (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
      (FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values)
      m(TupleTowers.tupW C M(u phi m)is)j xs).
  { eapply GeneralBlockCarrierFacts.decode_positive with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness);eassumption. }
  assert(hgraph:exists rl,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rl /\
    rr_ctor rl=cv_name ctor /\rr_nfields rl=nf /\rr_fire rl=FirePlain /\
    (forall r,WellDenoted(em_cval model)next theta r(instantiateLevels(cv_lparams rcv)us(rr_rhs rl)) /\
      interp(em_cval model)next theta r(instantiateLevels(cv_lparams rcv)us(rr_rhs rl))=
      interp(em_cval model)next theta base(instantiateLevels(cv_lparams rcv)us(rr_rhs rl))) /\
    SpineModel.Slots(interp(em_cval model)next theta base(instantiateLevels(cv_lparams rcv)us(rr_rhs rl)))(values++xs) /\
    SpineModel.apps(interp(em_cval model)next theta base(EConst(cv_name rcv)us))
      (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
    SpineModel.apps(interp(em_cval model)next theta base(instantiateLevels(cv_lparams rcv)us(rr_rhs rl)))(values++xs)).
  { eapply GeneralBlockGraphRule.future with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
      (i:=i)(major:=major);eassumption. }
  destruct hgraph as[rl[hl[_[_[_[hreading[hslots heq]]]]]]].
  assert(rl=rule)by(congruence);subst rl.
  assert(hreadHead:readAt dep inst=inst)by(unfold readAt;apply Syntax.closeN_of_no_fvar;exact hinst).
  set(argsOut:=firstn(InductiveBlocks.rulePrefixAt p i)(getAppArgs e)++skipn(rr_ctorParams rule)(getAppArgs prepared)).
  assert(hreadOut:readAt dep(mkAppN inst argsOut)=mkAppN inst(map(readAt dep)argsOut)).
  { rewrite SourceSpines.reading,hreadHead;reflexivity. }
  assert(hmapped:map(fun a=>interp(em_cval model)next theta rho(readAt dep a))argsOut=values++xs).
  { unfold argsOut;rewrite map_app,<-skipn_map,hnp;reflexivity. }
  assert(houtReady:Forall(SourceComparisonValues.Ready next model theta dep gamma rho)argsOut).
  { apply NonpointRuleSource.selected_forall;[exact hready|].
    exact(SourceComparisonValues.args next model theta dep gamma rho prepared(conj hgp hwp)). }
  change(forall r,WellDenoted(em_cval model)next theta r inst /\
    interp(em_cval model)next theta r inst=interp(em_cval model)next theta base inst)in hreading.
  assert(hout:WellDenoted(em_cval model)next theta rho(mkAppN inst(map(readAt dep)argsOut))).
  { apply SpineModel.wellDenoted_spine_of_slots;[exact(proj1(hreading rho))| |].
    - apply Forall_map,Forall_forall;intros a ha;exact(proj2(proj1(Forall_forall _ _)houtReady a ha)).
    - rewrite(proj2(hreading rho)),map_map,hmapped;exact hslots. }
  split;[rewrite hreadOut;exact hout|].
  destruct(GeneralBlockRecursorRuns.layout C M H env old ops decl rawp q out result witness pass
    i rcv major rhss m he hm hb)as[hp[hmi more]].
  assert(hprefixbound:InductiveBlocks.rulePrefixAt p i<=InductiveBlocks.majorIdxAt p i)by(rewrite hp,hmi;lia).
  pose proof(proj2(SourceRuntimeArguments.spine next(em_cval model)theta dep rho e(cv_name rcv)us
    (InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)hh hn hprefixbound hw))as hcall.
  change(interp(em_cval model)next theta rho(readAt dep e)=
    SpineModel.apps(interp(em_cval model)next theta base(EConst(cv_name rcv)us))(values++is++[x]))in hcall.
  rewrite hreadOut,SpineModel.interp_apps,map_map,hmapped,(proj2(hreading rho)).
  rewrite heval,hvalue in hcall;exact(eq_trans hcall heq).
Qed.
End Eta.
End GeneralBlockPositiveStep.
Print Assumptions GeneralBlockPositiveStep.reduction.
