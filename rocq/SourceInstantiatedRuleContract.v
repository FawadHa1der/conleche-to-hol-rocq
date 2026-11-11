(** Actual runtime universe arguments instantiate both the named recursor
    and its exact stored RHS. The declared-level guard and exact arity come
    from the executed generated checks; the source preserving substitution
    agrees with the declaration-restricted reading on every used level. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FormerCheckFacts BlockHoleFacts CtorReturn FieldInvariants CurriedFormerInstall CurriedConstructorInstall
  AssignedFormerApplications AcceptedPrefixParameters AcceptedMotiveRange FormerReplacementReading
  AcceptedSelectedMinor AcceptedPrefixApplications RecordedMinorSelection AcceptedRecursorStages
  BlockRecCheck FlatRecordedData ConstructorBatchFacts ConstructorGroupFacts CtorDataExtraction
  ClassOwnMetadata ClassMajorFacts ClassMotiveOrder ClassCtorFacts ClassFieldBounds
  BlockPrefixPositions BlockPrefixBindings GeneratedSlotList GeneratedSlotModel RecursiveMinor FlatRecursor TupleTower
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots AcceptedMinorModel SpineModel ConstructorDecoding IndexedCtor UnionRec RecursiveHypothesis
  AcceptedGraphRule InstalledRuleRHS InstalledRecursorEntry InstalledRuleSelection PositiveConstructorDecode
  GeneratedRecursorLevels GeneratedPrefixClosed ClassInputClosed FlatTableClosed AcceptedPrefixScope InductiveStageScopes
  SourceScopes GeneratedMinorResolution RecordedMinorResolution ClassCtorFacts BlockParameterValues BlockRecursorFacts
  GrowingReading RecursorBatchFacts AcceptedCtorReturn InstalledRuleSpine SignatureReading BareRecursorModel CheckedRuleTyping.
From ConLeche Require Import SourceClaims SourceFrame SourceFramedReading SourceFlatTableClosed SourceInstalledRuleSpine ConstructorDecoding.
From ConLeche Require Import SourceCertifiedInstalledRule SourceCertifiedRuleSpine SourceCertifiedRuleContract StoredRuleScopes UniverseRuleReading SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstantiatedRuleContract.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (theta:Name->nat)(recUs:list Level)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation phi:=(Level_substFn theta(GeneratedRecursorLevels.params p)recUs).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation cval2:=(em_cval model2).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(pds m)m.
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)(prop large:bool)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation table:=(FlatRecordedData.block ctx ctors dss).
Local Abbreviation ctorParams cv:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis unique:NoDup(map(fun ca=>cv_name(fst ca))(concat ctors)).
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis ctor_support:forall cv nf,In(cv,nf)(concat ctors)->ResolvedBlockValues.Support env1 ctx ids data(ctorParams cv).
Hypothesis ctor_declared:forall cv nf,In(cv,nf)(concat ctors)->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(ctorParams cv).
Hypothesis ctor_values:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\ forall psi,
  cval2(cv_name cv)psi=CurriedConstructorInstallation.curried C M H cval1 env1 psi ctx(w psi)(u psi)ids data base(ctorParams cv)m j.
Hypothesis defeq_current:forall dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis normal:forall psi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 psi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal(fun _=>0)dep e nf hr hf)). Qed.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis annotated:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env1 model1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Hypothesis source_slots:forall m j d,m<k->nth_error(data m)j=Some d->forall c cs cv nf recorded x,
  nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
  classCtorOf ops env2 p(map cv_type cvs)rd ms c(cv,nf)=ret x->
  Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(slots m j).
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis sized:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).

Variables(env3:Env)(model3:EnvModel env3)(block:list ConstantInfo)(gens:list ConstantVal)(envR:Env)
  (out:list(ConstantVal*(TargetMajor*list Expr))).
Local Abbreviation cval3:=(em_cval model3).
Local Abbreviation ks:=(GeneratedRecursorLevels.params p).
Local Abbreviation value psi m:=(FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 psi ctx(w psi)(u psi)ids data base
  (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval psi(genElim g))(BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m).
Local Abbreviation info i entry:=(CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules(Env_find env2)(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry)))).
Hypothesis installed:forall i entry,nth_error out i=Some entry->Env_find env3(cv_name(fst entry))=Some(info i entry) /\
  forall psi,cval3(cv_name(fst entry))psi=value psi(InductiveBlocks.recTgtAt p i).
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2 envR g(classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out.
Hypothesis growth23:EnvironmentGrowth.Grows env2 cval2 env3 cval3.
Hypothesis env2_exact:env2=InductiveBlocks.consBlockCtors(InductiveBlocks.bs_nP p)ctors env1.
Hypothesis scopes0:SourceScopes.Scoped env0.
Hypothesis ctor_count:length ctors=k.
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis elim_eq:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Hypothesis envR_exact:envR=classFeR p(genClasses g)gens(readClasses rd)env2.
Hypothesis env3_exact:env3=consBlockRecsT(Env_find env2)p 0 out env2.
Lemma rhs_related:SignatureReading.Related envR env3.
Proof. rewrite envR_exact,env3_exact;exact(BareRecursorModel.checked _ _ _ _ _ _ _ _ _ rules_run). Qed.
Definition rhsModel:EnvModel envR:=SignatureReading.model env3 envR(SignatureReading.symmetric _ _ rhs_related)model3.
Hypothesis rhs_infer:forall e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR rhsModel phi 0 e ty.
Variables(checkedMembers:list(InductiveBlocks.MemberShape*ConstantVal))(checkedSorts:list(list(list Level)))
  (nested:bool)(generated:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p checkedMembers=ret(ctors,checkedSorts).
Hypothesis members_shape:map fst checkedMembers=InductiveBlocks.bs_members p.
Hypothesis gen_run:genRecCheck ops env2 p nested(ctxParams ctx)table rd initial cvs block=ret generated.
Hypothesis large_flag:large=InductiveBlocks.bs_large p.
Hypothesis infer_current:forall psi dep e ty,opInfer ops env1 dep e=ret ty->SourceClaims.Full env1 model1 psi dep e ty.
Hypothesis sort_current:forall psi dep ty l,opEnsureSort ops env1 dep ty=ret l->SourceClaims.Red env1 model1 psi dep ty(ESort l).
Theorem instance: forall i rcv major rhss m j cv nf xs values is,
  length recUs=length(cv_lparams rcv)->
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  nth_error(majorCtors major)j=Some(cv,nf)->
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is->
  ConstructorDecoding.Fit C M H cval1 env1 phi(u phi)
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values)
    m(TupleTowers.tupW C M(u phi m)is)j xs->
  IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M
    (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is)->
  exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
  rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
  (forall rho,WellDenoted cval3 env3 theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)) /\
    interp cval3 env3 theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))=interp cval3 env3 theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))) /\
  SpineModel.Slots(interp cval3 env3 theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)))(values++xs) /\
  SpineModel.apps(interp cval3 env3 theta base(EConst(cv_name rcv)recUs))
    (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
  SpineModel.apps(interp cval3 env3 theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)))(values++xs).
Proof.
  intros i rcv major rhss m j cv nf xs values is hus hout hmember hm hctor hv his hfit hmem.
  assert(hcert:exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
  rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
  (forall rho,WellDenoted cval3 env3 phi rho(rr_rhs rule) /\
    interp cval3 env3 phi rho(rr_rhs rule)=interp cval3 env3 phi base(rr_rhs rule)) /\
  SpineModel.Slots(interp cval3 env3 phi base(rr_rhs rule))(values++xs) /\
  SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
    (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
  SpineModel.apps(interp cval3 env3 phi base(rr_rhs rule))(values++xs)).
  { eapply SourceCertifiedRuleContract.certified with(env0:=env0)(model0:=model0)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)
      (formerTys:=formerTys)(checkedMembers:=checkedMembers)(checkedSorts:=checkedSorts)(nested:=nested)(block:=block)(generated:=generated);
      eassumption. }
  destruct hcert as[rule[hr[hname[hfields[hfire[hreading[hslots he]]]]]]].
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _ pins types_run rules_run i rcv major rhss hout)as[hks hscopes].
  pose proof(proj1(Forall_forall _ _)hscopes rule(nth_error_In _ _ hr))as[hb[hf hl]].
  pose proof(UniverseRuleReading.constant env3 model3(cv_name rcv)(info i(rcv,(major,rhss)))ks theta recUs base base
    (proj1(installed i(rcv,(major,rhss))hout))hks)as hrec.
  assert(hlen:length recUs=length ks)by(now rewrite <-hks).
  assert(hread:forall rho,
    interp cval3 env3 theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))=interp cval3 env3 phi rho(rr_rhs rule) /\
    (WellDenoted cval3 env3 theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))<->WellDenoted cval3 env3 phi rho(rr_rhs rule))).
  { intro rho;rewrite hks;exact(UniverseRuleReading.instantiated env3 model3 ks recUs(rr_rhs rule)hl hlen theta rho). }
  exists rule;split;[exact hr|split;[exact hname|split;[exact hfields|split;[exact hfire|split]]]].
  - intro rho;destruct(hread rho)as[hv' hw'];split.
    + apply(proj2 hw');exact(proj1(hreading rho)).
    + rewrite hv',(proj1(hread base));exact(proj2(hreading rho)).
  - split.
    + rewrite(proj1(hread base));exact hslots.
    + rewrite hrec,(proj1(hread base));exact he.
  Unshelve. all:assumption.
Qed.
Theorem future:forall next(modelNext:EnvModel next),
  SourceModelExtension.Holds env3 cval3 next(em_cval modelNext)->forall i rcv major rhss m j cv nf xs values is,
  length recUs=length(cv_lparams rcv)->
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  nth_error(majorCtors major)j=Some(cv,nf)->
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is->
  ConstructorDecoding.Fit C M H cval1 env1 phi(u phi)
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values)
    m(TupleTowers.tupW C M(u phi m)is)j xs->
  IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M
    (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is)->
  exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
  rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
  (forall rho,WellDenoted (em_cval modelNext)next theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)) /\
    interp (em_cval modelNext)next theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))=interp (em_cval modelNext)next theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))) /\
  SpineModel.Slots(interp (em_cval modelNext)next theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)))(values++xs) /\
  SpineModel.apps(interp (em_cval modelNext)next theta base(EConst(cv_name rcv)recUs))
    (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
  SpineModel.apps(interp (em_cval modelNext)next theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)))(values++xs).
Proof.
  intros next modelNext extension i rcv major rhss m j cv nf xs values is hus hout hmember hm hctor hv his hfit hmem.
  destruct(instance i rcv major rhss m j cv nf xs values is hus hout hmember hm hctor hv his hfit hmem)
    as[rule[hr[hname[hfields[hfire[hreading[hslots he]]]]]]].
  assert(hhead:WellDenoted cval3 env3 theta base(EConst(cv_name rcv)recUs)).
  { exists(info i(rcv,(major,rhss)));split;[exact(proj1(installed i(rcv,(major,rhss))hout))|exact hus]. }
  pose proof(proj1(SourceModelExtension.denotation _ _ _ _ extension _ theta base hhead))as hrec.
  assert(hread:forall rho,
    interp(em_cval modelNext)next theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))=
      interp cval3 env3 theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)) /\
    WellDenoted(em_cval modelNext)next theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))).
  { intro rho;exact(SourceModelExtension.denotation _ _ _ _ extension _ theta rho(proj1(hreading rho))). }
  exists rule;split;[exact hr|split;[exact hname|split;[exact hfields|split;[exact hfire|split]]]].
  - intro rho;split;[exact(proj2(hread rho))|].
    rewrite(proj1(hread rho)),(proj1(hread base));exact(proj2(hreading rho)).
  - split;[rewrite(proj1(hread base));exact hslots|].
    rewrite hrec,(proj1(hread base));exact he.
Qed.
End Minor.
End SourceInstantiatedRuleContract.
Print Assumptions SourceInstantiatedRuleContract.instance.
Print Assumptions SourceInstantiatedRuleContract.future.
