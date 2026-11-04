(** Accepted graph recursors have nonpoint majors whenever their graded
    result is nonpoint. This discharges source preparation congruence. *)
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
  GrowingReading RecursorBatchFacts AcceptedCtorReturn AcceptedInstalledRule AcceptedSpinalRule PositiveCarrierShape
  ConstructorApplicationShape FrozenConstructorApplications ConstructorGroupFacts FieldWalkFacts
  SignatureReading BareRecursorModel CheckedRuleTyping AcceptedRuleSpine ConstructorInstanceShape AcceptedInstanceRule UniverseRuleReading StoredRuleScopes AcceptedUniverseRule AcceptedUniverseReduction AcceptedPropRecursor AcceptedRegimeReduction AcceptedRuleLayout StoredRuleMetadata StoredRuleSelection AcceptedMetadataReduction AcceptedSelectedReduction IotaExecution IotaRunFacts NonpointRule NonpointMajor.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedMajorLaw.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (theta:Name->nat)(recUs:list Level)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Let phi:Name->nat:=Level_substFn theta(GeneratedRecursorLevels.params p)recUs.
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
Hypothesis whnf:forall psi,WhnfTypeReading cval1 env1 psi ops.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis graded:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->GradedOn cval1 env1 phi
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
Theorem law:forall i rcv major rhss m,
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  (Level_eval phi(genElim g)=0 \/ w phi<>0)->length recUs=length(cv_lparams rcv)->
  NonpointMajor.Law(interp cval3 env3 theta base(EConst(cv_name rcv)recUs))(InductiveBlocks.majorIdxAt p i).
Proof.
  intros i rcv major rhss m hout hmember hm hregime hus rargs x hrlen hslots hne.
  assert(hown:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))(genClasses g)).
  { rewrite gen_classes;apply(ClassOwnMetadata.classesNfs_own ops env2 p(map cv_type cvs)table initial ms ctors(ctxParams ctx));
      [exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes_run)|exact normals_run]. }
  destruct(AcceptedRuleLayout.entry ops env0 env1 env2 envR rawp p isRec cvs ctx holes ctors g pre ids(readClasses rd)gens out
    block_run context_run hown gen_params gen_np prefix_run index_fields types_run rules_run i rcv major rhss m hout hmember hm)
    as[hrp[hmi[hparamsctx hindices]]].
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _ pins types_run rules_run i rcv major rhss hout)as[hks hscopes].
  destruct(installed i(rcv,(major,rhss))hout)as[hlookup hvalue].
  pose proof(UniverseRuleReading.constant env3 model3(cv_name rcv)(info i(rcv,(major,rhss)))ks theta recUs base base
    hlookup hks)as hrecRead.
  change(interp cval3 env3 theta base(EConst(cv_name rcv)recUs)=interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))in hrecRead.
  rewrite hrecRead in hslots,hne.
  rewrite hmi in hrlen.
  assert(hprefixlen:length(firstn(length pre)rargs)=length(FlatTelescopeAccessibility.readFields 0 pre))
    by(rewrite length_firstn,ConstructorFieldInvariants.readFields_length,hrlen;lia).
  assert(hindexlen:length(skipn(length pre)rargs)=length(ids m))by(rewrite length_skipn,hrlen;lia).
  destruct hregime as[hprop|hpos].
  - exfalso.
    eapply(AcceptedPropRecursor.no_nonpoint C M H)with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (ctx:=ctx)(holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)(ids:=ids)(dss:=dss)(base:=base)
      (ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)(slots:=slots)
      (formerTys:=formerTys)(envR:=envR)(block:=block)(gens:=gens)(out:=out)(i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)
      (m:=m)(values:=firstn(length pre)rargs)(is:=skipn(length pre)rargs)(x:=x);
      try eassumption;rewrite app_assoc,firstn_skipn;assumption.
  - edestruct(AcceptedSpinalRule.fits C M H)with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (ctx:=ctx)(holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)(ids:=ids)(dss:=dss)(base:=base)
      (ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)(slots:=slots)
      (formerTys:=formerTys)(envR:=envR)(block:=block)(gens:=gens)(out:=out)(i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)
      (m:=m)(values:=firstn(length pre)rargs)(is:=skipn(length pre)rargs)(x:=x)
      as[hv[his hmem]];try eassumption.
    + rewrite app_assoc,firstn_skipn;exact hslots.
    + rewrite app_assoc,firstn_skipn;exact hne.
    + assert(hchecked:forall q,q<k->forall d,In d(data q)->FlatBlockAccessibility.DatumChecked ops env1 ctx d).
      { intros q hq d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment q d hd). }
      assert(hi:TupleTowers.tupW C M(u phi m)(skipn(length pre)rargs) ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids
        (HoleMonotonicity.consList(firstn(ctxNumParams ctx)(firstn(length pre)rargs))base)m)
        by(exact(MemberHoleFrames.indices_fit C M H cval1 env1 phi(u phi)ids _ m _ his)).
      exact(proj2(PositiveCarrierShape.proper C M H cval1 env1 phi ops ctx(w phi)(u phi)ids
        (HoleMonotonicity.consList(firstn(ctxNumParams ctx)(firstn(length pre)rargs))base)data(whnf phi)hchecked scoped
        (graded _ hv)(sized _ hv)arity OccChoice TupleExt TreeMeta m _ _ hpos hm hi hmem)).
Qed.
End Minor.
End AcceptedMajorLaw.
Print Assumptions AcceptedMajorLaw.law.
