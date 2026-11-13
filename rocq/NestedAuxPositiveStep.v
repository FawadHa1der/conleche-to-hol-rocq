(** Actual auxiliary non-K/non-case-three reductions derive positivity
    from the executed source flags at the fitted call prefix. *)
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
From ConLeche Require Import SourceConstructedPositiveStep SourceConstructedAuxUniverse StoredCapabilitySyntax IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAuxPositiveStep.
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
Hypothesis capabilities:StoredCapabilitySyntax.Coverage envC allBlocks.
Theorem reduction:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds out(em_cval model)next(em_cval nextModel)->
  forall theta c cv major rhss us dep e prepared rule ctorUs actor anp anf,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=None->
  In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  getAppFn e=EConst(cv_name cv)us->length(getAppArgs e)=InductiveBlocks.majorIdxAt(passShape q)c+1->
  length us=length(cv_lparams cv)->
  SourceClaims.Red next nextModel theta dep(nth(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)(EBVar 0))prepared->
  getAppFn prepared=EConst(rr_ctor rule)ctorUs->length(getAppArgs prepared)=rr_ctorParams rule+rr_nfields rule->
  Env_find next(rr_ctor rule)=Some(CICtor actor anp anf)->rr_k rule=false->
  IotaExecution.iotaCase3 next rule actor
    (fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams actor)(getAppArgs e)(InductiveBlocks.rulePrefixAt(passShape q)c)))=false->
  SourceClaims.Red next nextModel theta dep e
    (mkAppN(instantiateLevels(cv_lparams cv)us(rr_rhs rule))
      (firstn(InductiveBlocks.rulePrefixAt(passShape q)c)(getAppArgs e)++skipn(rr_ctorParams rule)(getAppArgs prepared))).
Proof.
  intros next nextModel future theta c cv major rhss us dep e prepared rule ctorUs actor anp anf
    row outside member head count arity red preparedHead preparedCount actorFound nonK noCase.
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
  destruct(SourceConstructedActualRuntime.call C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated
    next nextModel future c cv major rhss row theta rho us dep e head count denoted nonpoint)as[prefixFit[indexFit majorFit]].
  change(HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs)in prefixFit.
  pose proof(SourceConstructedAuxUniverse.positive C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts capabilities
    next nextModel(SourceModelExtension.trans _ _ _ _ _ _ growth future)
    theta c cv major rhss rule actor anp anf us(getAppArgs e)base xs
    row outside member actorFound arity nonK noCase prefixFit)as positive.
  exact(proj2(proj2(SourceConstructedPositiveStep.reduction C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated runtime
    next nextModel future theta c cv major rhss us dep e prepared rule ctorUs row member positive
    head count arity red preparedHead preparedCount framed))gamma rho compatible saturated leaves denoted nonpoint).
Qed.
End Constructed.
End NestedAuxPositiveStep.
Print Assumptions NestedAuxPositiveStep.reduction.
