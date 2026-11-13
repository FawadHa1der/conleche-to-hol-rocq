(** Positive-universe reductions for every actual returned class, using
    the constructed runtime companion of its selected stored datum. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredHoleContext
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceConstructedFullContext
  SourceConstructedNodeData SourceReflectedClassParameters SourcePassContextParameters
  SourceReturnedClassCoverage SourceRootParameterContext SourceRootValuation SourceNodeContextMotive SourceStackBindings
  SourceSignedContext StoredPresentationVisibility StoredContainerCoverage StoredLfpDatum StoredFamilySelection
  SourceNodeList SourceCanonicalClasses SourceTargetClasses SourceVariableBindings SourceOpenBindings
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator
  StoredClassTarget StoredGroupCoordinates StoredClassArity StoredFormerSyntax ClassGeneratedInputs ClassOutsideFacts LevelCompare CtorReturn FieldInvariants
  SourceConstructedOwnSelection SourceConstructedOutsideSelection SourceReturnedClassRows NestedStoredMetadata AcceptedFormerDomains BlockRecCheck
  SourceConstructedClassContext SourceTargetKeyFrame PrefixParameterValues GeneratedMajorReading SourceFrame FlatPosMono OpenTyping SourceReturnedOwnMetadata SourceConstructedGeneratedFrame SourceConstructedGeneratedSelection
  SourceConstructedClassReading StoredGeneratedIndexReading StoredGeneratedMajorReading StoredUniverseProducts StoredUniverseReading
  StoredUniverseCarrier StoredParameterLevels StoredFormerLevels StoredFormerSignature StoredLevelSyntax
  GeneratedMotiveReading RecursiveHypothesis TupleTower SourceClassPoint StoredClassFamily OpenSyntaxFacts SourceConstructedGeneratedReading
  GeneratedCheckedSignature GeneratedClassMinor GeneratedClassRecursorValue StoredIndexProjection
  RecursorBatchFacts ClassFieldBounds MotiveSlotFacts RecursiveSlotModel GeneratedCallData GeneratedPrefixClosed GeneratedClassMinorLevels SourceConstructedCurriedLevelValue SourceConstructedRecursorValue SourceConstructedClassBound
  SourceConstructedCurriedGraph SourceConstructedCurriedType SourceConstructedRecursorDeclarations
  SourceConstructedRecursorTyping EnvExtend EnvironmentGrowth GrowingReading SourceConstructedNamedRecursor.
From ConLeche Require Import SourceConstructedClassStep SourceConstructedRecursorModel NestedRecursorTableModel
  NestedBlockData SourceDataInvariant.
From ConLeche Require Import SourceConstructedActualRecursorModel.
From ConLeche Require Import SourceAssignedRuleEquation SourceAssignedCallFit SourceAssignedRecursorReading SpineModel.
From ConLeche Require Import SourceConstructedActualRuntime SourceConstructedCarrierPresentation SourceConstructedClassGuard
  NestedOwnRuleOrigins NestedRuntimeConstructor StoredRhsScopeInstall CachedStoredFrames SourceClaims SourceRuntimeArguments
  SourcePreparedRuleContext SourceComparisonValues SourceIotaCertificates SourceSpines SourceFrame SourceContext
  NonpointRuleSource StoredRecursorLayout SourceConstructedClassUniverse IndexedCtor.
From ConLeche Require Import StoredRuleOrigins StoredConstructorRuntime SourceStoredConstructorShape
  SourceConstructedConstructorEntry StoredConstructorReading StoredClassFamily ContainerCtorLookup.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedPositiveStep.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation allBlocks:=(SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation nested:=(blockNestedBit(passShape q)(passKinds q)).
Local Abbreviation block:=decl.
Variables(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Variable base:nat->V.
Local Abbreviation value:=(SourceConstructedRecursorValue.value C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta recs g pre base).
Local Abbreviation bound phi:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi).
Local Abbreviation step phi:=(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base).
Definition recursor:=SourceConstructedActualRecursorModel.model C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base.
Local Abbreviation recEnv:=(consBlockRecsT(Env_find envC)(passShape q)0 recs envC).
Theorem recursor_growth:EnvironmentGrowth.Grows envC(em_cval middle)recEnv(em_cval recursor).
Proof. exact(SourceConstructedActualRecursorModel.growth C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base). Qed.
Hypothesis generated:genRecCheck(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)decl=ret recs.
Definition model:EnvModel out:=NestedRecursorTableModel.model C M H env old mode fuel decl raw q out result recs generated recursor.
Theorem extension:SourceModelExtension.Holds recEnv(em_cval recursor)out(em_cval model).
Proof. exact(NestedRecursorTableModel.extension C M H env old mode fuel decl raw q out result recs generated recursor). Qed.
Theorem growth:SourceModelExtension.Holds envC(em_cval middle)out(em_cval model).
Proof. exact(NestedRecursorTableModel.middle_extension C M H env old mode fuel decl raw q out result recs generated recursor recursor_growth). Qed.
Local Definition assigned:SourceAssignedRecursorReading.Holds envC(passShape q)recs value recEnv(em_cval recursor):=
  SourceConstructedActualRecursorModel.entries C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base.
Local Abbreviation point phi:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation carrier phi:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation fitted phi:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation injection phi:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Hypothesis runtime:StoredConstructorRuntime.Coverage C M H out(em_cval model)allBlocks.
Theorem reduction:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds out(em_cval model)next(em_cval nextModel)->
  forall theta c cv major rhss us dep e prepared rule ctorUs,
  nth_error recs c=Some(cv,(major,rhss))->
  In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  Level_eval(Level_substFn theta(cv_lparams cv)us)(InductiveBlocks.bs_resSort(passShape q))<>0->
  getAppFn e=EConst(cv_name cv)us->length(getAppArgs e)=InductiveBlocks.majorIdxAt(passShape q)c+1->
  length us=length(cv_lparams cv)->
  SourceClaims.Red next nextModel theta dep(nth(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)(EBVar 0))prepared->
  getAppFn prepared=EConst(rr_ctor rule)ctorUs->length(getAppArgs prepared)=rr_ctorParams rule+rr_nfields rule->
  SourceClaims.Red next nextModel theta dep e
    (mkAppN(instantiateLevels(cv_lparams cv)us(rr_rhs rule))
      (firstn(InductiveBlocks.rulePrefixAt(passShape q)c)(getAppArgs e)++skipn(rr_ctorParams rule)(getAppArgs prepared))).
Proof.
  intros next nextModel future theta c cv major rhss us dep e prepared rule ctorUs row member positive head count arity red preparedHead preparedCount.
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ member)
    as(j&ctor&nf&rhs&ruleAt&majorCtor&rhsAt&name&fields&params&body&fire).
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  pose proof(StoredRhsScopeInstall.entry _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    c cv major rhss row(Env_find envC)(InductiveBlocks.rulePrefixAt(passShape q)c))as scope.
  destruct(proj1(Forall_forall _ _)scope rule member)as[closed bounded].
  set(inst:=instantiateLevels(cv_lparams cv)us(rr_rhs rule)).
  assert(instClosed:hasFvar inst=false)by(unfold inst;rewrite CachedStoredFrames.levels_fvar;exact closed).
  assert(instBound:BlockPositivity.bvarBound inst=0)by(unfold inst;rewrite CachedStoredFrames.levels_bound;exact bounded).
  intros framed.
  destruct(SourcePreparedRuleContext.reduct_frame next nextModel theta dep e(InductiveBlocks.majorIdxAt(passShape q)c)prepared inst
    (InductiveBlocks.rulePrefixAt(passShape q)c)(rr_ctorParams rule)count red instClosed instBound framed)as[outFrame outLeaves].
  split;[exact outFrame|split;[exact outLeaves|]].
  intros gamma rho compatible saturated leaves denoted nonpoint.
  set(phi:=Level_substFn theta(cv_lparams cv)us).
  set(read:=fun a=>interp(em_cval nextModel)next theta rho(readAt dep a)).
  set(xs:=map read(firstn(InductiveBlocks.rulePrefixAt(passShape q)c)(getAppArgs e))).
  set(is:=map read(skipn(InductiveBlocks.rulePrefixAt(passShape q)c)(firstn(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)))).
  set(x:=read(nth(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)(EBVar 0))).
  set(fs:=skipn(majorNumParams major)(map read(getAppArgs prepared))).
  destruct(SourceConstructedActualRuntime.call C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated
    next nextModel future c cv major rhss row theta rho us dep e head count denoted nonpoint)as[prefixFit[indexFit majorFit]].
  change(HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs)in prefixFit.
  change(GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is)in indexFit.
  change(P.mem C x(P.app C M(carrier phi xs c)(point phi c is)))in majorFit.
  assert(indexMember:P.mem C(point phi c is)(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c)).
  { apply(GeneratedClassRecursorValue.index_member C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is).
    - exact(SourceConstructedClassGuard.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit).
    - exact indexFit. }
  assert(majorNonpoint:x<>P.pt C M).
  { exact(SourceConstructedCarrierPresentation.nonpoint C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c(point phi c is)x cb
      indexMember positive majorFit). }
  pose proof(SourceComparisonValues.args next nextModel theta dep gamma rho e(conj(conj framed(conj compatible leaves))denoted))as ready.
  assert(majorIn:In(nth(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)(EBVar 0))(getAppArgs e))by(apply nth_In;lia).
  destruct(proj1(Forall_forall _ _)ready _ majorIn)as[[majorFrame[majorContext majorLeaves]]majorDenoted].
  destruct(proj2(proj2(red majorFrame))gamma rho majorContext saturated majorLeaves majorDenoted majorNonpoint)as[preparedDenoted same].
  change(x=interp(em_cval nextModel)next theta rho(readAt dep prepared))in same.
  assert(preparedGood:SourceIotaCertificates.Good next nextModel theta dep gamma rho prepared).
  { exact(SourcePreparedRuleContext.good next nextModel theta dep _ _ red gamma rho(conj majorFrame(conj majorContext majorLeaves))). }
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(cm:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  pose(psi:=SourceCanonicalClasses.levels envC recs phi c).
  pose(frame:=SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
  destruct(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded memberBound].
  fold datum cm in recorded,memberBound.
  destruct(SourceConstructedConstructorEntry.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit
    c j ctor nf cb ltac:(rewrite selected;exact majorCtor))as[entry args].
  fold datum cm in entry;rewrite selected in entry.
  pose proof(StoredConstructorReading.lookup C M H datum envC cm j ctor(majorNumParams major)nf entry)as constructorFound.
  pose proof(SourceModelExtension.lookup _ _ _ _(SourceModelExtension.trans _ _ _ _ _ _ growth future)_ _ constructorFound)as futureConstructor.
  assert(jbound:j<StoredLfpDatum.constructorCount datum cm).
  { pose proof(proj2(SourceConstructedConstructorEntry.container C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c cb))as size.
    fold datum cm in size;rewrite <-size,selected;apply nth_error_Some;rewrite majorCtor;discriminate. }
  assert(rawIndex:P.mem C(point phi c is)(StoredLfpDatum.indices C M H datum psi frame cm)).
  { exact(proj2(StoredClassFamily.index_member C M H
      (SourceCanonicalClasses.datum own allBlocks envC recs)
      (SourceCanonicalClasses.levels envC recs phi)
      (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs)
      (SourceCanonicalClasses.member own allBlocks envC(passShape q)recs)
      (SourceCanonicalClasses.guard C M H own(em_cval middle)envC(passShape q)recs phi base xs)c(point phi c is)indexMember)). }
  assert(satisfied:StoredLfpDatum.ParameterSat C M H datum psi frame).
  { exact(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit). }
  assert(levelPositive:StoredLfpDatum.level datum psi<>0).
  { unfold datum,psi;rewrite(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit);exact positive. }
  assert(ctorName:StoredLfpDatum.constructorName datum cm j=cv_name ctor).
  { symmetry;exact(ContainerCtorLookup.found_name envC _ _ constructorFound). }
  assert(preparedValue:interp(em_cval nextModel)next theta rho(readAt dep prepared)=injection phi c j fs).
  { exact(SourceStoredConstructorShape.positive C M H datum next(em_cval nextModel)
      (StoredConstructorRuntime.extension C M H datum out(em_cval model)next(em_cval nextModel)future(runtime datum recorded))
      cm j ctor(majorNumParams major)nf memberBound jbound futureConstructor theta rho dep prepared ctorUs psi frame(point phi c is)
      ltac:(rewrite ctorName,<-name;exact preparedHead)
      ltac:(rewrite <-params,<-fields;exact preparedCount)preparedDenoted levelPositive satisfied rawIndex
      ltac:(change(P.mem C(interp(em_cval nextModel)next theta rho(readAt dep prepared))(P.app C M(carrier phi xs c)(point phi c is)));rewrite <-same;exact majorFit)). }
  assert(fieldCount:length fs=nf).
  { unfold fs;rewrite length_skipn,length_map,preparedCount,params,fields;lia. }
  assert(payload:fitted phi xs c(point phi c is)j fs).
  { apply(SourceConstructedCarrierPresentation.decode_selected C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit
      c(point phi c is)j ctor nf fs cb indexMember positive ltac:(rewrite selected;exact majorCtor)fieldCount).
    rewrite <-preparedValue,<-same;exact majorFit. }
  destruct(SourceConstructedActualRuntime.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated
    next nextModel future c cv major rhss row theta us xs is j fs rule ruleAt arity prefixFit indexFit payload rho)
    as[rhsDenoted[slots equation]].
  change(WellDenoted(em_cval nextModel)next theta rho inst)in rhsDenoted.
  change(SpineModel.Slots(interp(em_cval nextModel)next theta rho inst)(xs++fs))in slots.
  assert(readHead:readAt dep inst=inst)by(unfold readAt;apply Syntax.closeN_of_no_fvar;exact instClosed).
  set(argsOut:=firstn(InductiveBlocks.rulePrefixAt(passShape q)c)(getAppArgs e)++skipn(rr_ctorParams rule)(getAppArgs prepared)).
  assert(readOut:readAt dep(mkAppN inst argsOut)=mkAppN inst(map(readAt dep)argsOut)).
  { rewrite SourceSpines.reading,readHead;reflexivity. }
  assert(mapped:map(fun a=>interp(em_cval nextModel)next theta rho(readAt dep a))argsOut=xs++fs).
  { unfold argsOut;rewrite map_app,<-skipn_map,params;reflexivity. }
  assert(outReady:Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)argsOut).
  { apply NonpointRuleSource.selected_forall;[exact ready|].
    exact(SourceComparisonValues.args next nextModel theta dep gamma rho prepared(conj preparedGood preparedDenoted)). }
  split.
  - rewrite readOut;apply SpineModel.wellDenoted_spine_of_slots;[exact rhsDenoted| |].
    + apply Forall_map,Forall_forall;intros a ha;exact(proj2(proj1(Forall_forall _ _)outReady a ha)).
    + rewrite map_map,mapped;exact slots.
  - destruct(StoredRecursorLayout.accepted _ _ _ _ _ _ _ _
      (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
      (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[pl[ml ordered]].
    pose proof(proj2(SourceRuntimeArguments.spine next(em_cval nextModel)theta dep rho e(cv_name cv)us
      (InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)head count ordered denoted))as call.
    change(interp(em_cval nextModel)next theta rho(readAt dep e)=
      SpineModel.apps(interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us))(xs++is++[x]))in call.
    rewrite readOut,SpineModel.interp_apps,map_map,mapped.
    rewrite same,preparedValue in call;exact(eq_trans call equation).
Qed.
End Constructed.
End SourceConstructedPositiveStep.
Print Assumptions SourceConstructedPositiveStep.reduction.
