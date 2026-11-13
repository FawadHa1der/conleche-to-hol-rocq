(** Actual generated RHS computation at canonically fitted constructor
    fields. Raw field fitting, closure, typing and application slots are
    derived from acceptance and the stored constructor entry. *)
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
  SourceConstructedRecursorTyping EnvExtend EnvironmentGrowth GrowingReading SourceConstructedRecursorModel SpineModel UnionRec SourceConstructedRecursorReading SourceConstructedParameterOpeners
  GeneratedPrefixReading GeneratedLambdaReading UniverseRuleReading StoredRuleScopes GeneratedRecursorLevels SourceConstructedRecursivePrefix SourceConstructedHypothesisRuntime
  GeneratedCallRuntimeList GeneratedCallCallees GeneratedCallSupport GeneratedCallRuntimeGrowth GeneratedSlotList FlatFieldTelescope SourceConstructedCallRuntimeList SourceConstructedRuleInputs
  SourceConstructedMinorSelection SourceConstructedMinorScopes SourceConstructedCallSupport GeneratedClassRuleReading
  GeneratedMinorReading MinorSlotFacts InductiveValueTransfer GeneratedRuleDomains GeneratedMinorNameSupport ReadNameSupport.
From ConLeche Require Import SourceConstructedRuleReading SourceConstructedRuleSpine SourceConstructedRawFieldFit SourceConstructedConstructorEntry.
From ConLeche Require Import SourceConstructedRuleComputation SourceConstructedClassGuard
  SourceConstructedClassGraphData SourceConstructedPassForest NestedClassInd StoredRuleOrigins SourceConstructedBareRuleTyping.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRuleEquation.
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
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Variable base:nat->V.
Local Abbreviation value:=(SourceConstructedRecursorValue.value C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta recs g pre base).
Local Abbreviation bound phi:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi).
Local Abbreviation step phi:=(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base).
Hypothesis steps:forall phi xs,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  forall u,P.mem C u(GeneratedClassRecursorValue.universe C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs)->
  forall e,GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs u e->forall F,
  P.mem C F(P.piSet C M(GeneratedClassRecursorValue.predecessors C M H own allBlocks(em_cval middle)envC(passShape q)recs
    g(passReading q)phi base xs e)(bound phi xs))->P.mem C(step phi xs e F)(bound phi xs u).
Hypothesis regime:forall phi,Level_eval phi(genElim g)=0 \/Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0.
Local Definition model:=SourceConstructedRecursorModel.model C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime.
Local Abbreviation finalEnv:=(consBlockRecsT(Env_find envC)(passShape q)0 recs envC).
Local Abbreviation ks:=(GeneratedRecursorLevels.params(passShape q)).
Local Abbreviation atPrefix phi:=(GeneratedClassRecursorValue.atPrefix C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base(Level_eval phi(genElim g))(bound phi)(step phi)).
Local Abbreviation indices phi xs:=(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation fitted phi xs:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation recursor phi:=(GeneratedClassRecursorValue.recursor C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base(Level_eval phi(genElim g))(bound phi)(step phi)).
Local Abbreviation predecessors phi:=(GeneratedClassRecursorValue.predecessors C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base).
Local Abbreviation point phi:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation injection phi:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Local Abbreviation carrier phi:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Theorem checked:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall theta us xs is j fs,
  let phi:=Level_substFn theta(cv_lparams cv)us in
  length us=length(cv_lparams cv)->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is->
  fitted phi xs c(point phi c is)j fs->
  exists rhs,nth_error rhss j=Some rhs /\forall rho,
  WellDenoted(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us rhs) /\
  SpineModel.Slots(interp(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us rhs))(xs++fs) /\
  SpineModel.apps(interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us))(xs++is++[injection phi c j fs])=
  SpineModel.apps(interp(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us rhs))(xs++fs).
Proof.
  intros next nextModel extension c cv major rhss row theta us xs is j fs phi levelCount prefixFit indexFit fits.
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[levels scope].
  assert(index:P.mem C(point phi c is)(indices phi xs c)).
  { exact(GeneratedClassRecursorValue.index_member C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base
      xs c is(SourceConstructedClassGuard.checked C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit)indexFit). }
  destruct(SourceConstructedConstructorEntry.selected C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j cb(proj1 fits))
    as[ctor[nf selected]].
  assert(ctorBound:j<length(majorCtors(SourceTargetClasses.major recs c)))by(apply nth_error_Some;rewrite selected;discriminate).
  assert(decoded:GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs
    (UnionRecursion.tagged C M c(point phi c is)(injection phi c j fs))(c,(j,fs))).
  { split;[exact cb|split;[exact ctorBound|exists(point phi c is);exact(conj index(conj fits eq_refl))]]. }
  destruct(SourceConstructedPassForest.checked C M H env old prior mode fuel decl raw q out result)
    as[trees[recorded[execution rest]]].
  pose proof(SourceConstructedClassGraphData.injection_mem C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution
    c(point phi c is)j fs cb index fits)as majorFit.
  assert(phiEq:phi=Level_substFn theta ks us)by(unfold phi;rewrite levels;reflexivity).
  destruct(SourceConstructedRuleComputation.instance C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
    next nextModel extension theta us xs c(point phi c is)j fs ltac:(rewrite <-levels;exact levelCount)
    ltac:(rewrite <-phiEq;exact prefixFit)cb ltac:(rewrite <-phiEq;exact index)ltac:(rewrite <-phiEq;exact fits))
    as[rhs[rhsAt right]].
  change(nth_error(snd(snd(nth c recs SourceTargetClasses.defaultRow)))j=Some rhs)in rhsAt.
  pose proof(nth_error_nth _ _ SourceTargetClasses.defaultRow row)as rowValue.
  assert(selectedRhs:nth_error rhss j=Some rhs).
  { exact(eq_ind _ (fun entry=>nth_error(snd(snd entry))j=Some rhs)rhsAt _ rowValue). }
  exists rhs;split;[exact selectedRhs|intro rho].
  destruct(right rho)as[denoted[slots equation]].
  rewrite <-levels in denoted,slots;split;[exact denoted|split;[exact slots|]].
  etransitivity.
  - exact(SourceConstructedRecursorReading.full_rule C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
      next nextModel extension c cv major rhss row theta rho us xs is(injection phi c j fs)(c,(j,fs))
      prefixFit indexFit majorFit decoded).
  - rewrite <-phiEq in equation;rewrite <-levels in equation;symmetry;exact equation.
Qed.
Theorem stored:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall theta us xs is j fs rule,
  let phi:=Level_substFn theta(cv_lparams cv)us in
  nth_error(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)j=Some rule->
  length us=length(cv_lparams cv)->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is->
  fitted phi xs c(point phi c is)j fs->forall rho,
  WellDenoted(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us(rr_rhs rule)) /\
  SpineModel.Slots(interp(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us(rr_rhs rule)))(xs++fs) /\
  SpineModel.apps(interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us))(xs++is++[injection phi c j fs])=
  SpineModel.apps(interp(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us(rr_rhs rule)))(xs++fs).
Proof.
  intros next nextModel extension c cv major rhss row theta us xs is j fs rule phi ruleAt count prefixFit indexFit fits rho.
  destruct(checked next nextModel extension c cv major rhss row theta us xs is j fs count prefixFit indexFit fits)
    as[rhs[rhsAt equation]].
  destruct(StoredRuleOrigins.indexed _ _ _ _ _ _ _ ruleAt)
    as[ctor[nf[body[ctorAt[bodyAt[ctorName[fieldCount[paramCount[bodyEq fire]]]]]]]]].
  rewrite rhsAt in bodyAt;injection bodyAt as bodyAt;rewrite bodyEq,<-bodyAt;exact(equation rho).
Qed.
Theorem reading:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall rule,
  In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  forall theta us,length us=length(cv_lparams cv)->forall rho,
  WellDenoted(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us(rr_rhs rule)) /\
  interp(em_cval nextModel)next theta rho(instantiateLevels(cv_lparams cv)us(rr_rhs rule))=
  interp(em_cval model)finalEnv(Level_substFn theta(cv_lparams cv)us)base(rr_rhs rule).
Proof.
  intros next nextModel extension c cv major rhss row rule inside theta us count rho.
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ inside)
    as[j[ctor[nf[rhs[ruleAt[ctorAt[rhsAt[ctorName[fieldCount[paramCount[bodyEq fire]]]]]]]]]]].
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)
    as[target[cvAt[targetAt[majorEq run]]]].
  pose proof(StoredRuleScopes.generated _ _ _ _ _ _ _ _ _ run)as scopes.
  destruct(proj1(Forall_forall _ _)scopes rhs(nth_error_In _ _ rhsAt))as[bounded[closed levels]].
  pose proof(SourceConstructedRecursorModel.growth C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime)as modelGrowth.
  destruct(SourceConstructedBareRuleTyping.future_returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified nested block recs g pre gens facts model modelGrowth next nextModel extension
    c cv major rhss row j rhs rhsAt(Level_substFn theta(cv_lparams cv)us)base rho)as[denoted frozen].
  destruct(UniverseRuleReading.instantiated next nextModel(cv_lparams cv)us rhs levels count theta rho)as[instantiated typing].
  rewrite bodyEq;split;[exact(proj2 typing denoted)|rewrite instantiated;exact frozen].
Qed.
End Constructed.
End SourceConstructedRuleEquation.
Print Assumptions SourceConstructedRuleEquation.checked.
Print Assumptions SourceConstructedRuleEquation.stored.
Print Assumptions SourceConstructedRuleEquation.reading.
