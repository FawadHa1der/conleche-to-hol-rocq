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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRuleComputation.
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
Theorem checked:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall theta us xs c t j fs,
  let phi:=Level_substFn theta ks us in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  c<length recs->P.mem C t(indices phi xs c)->fitted phi xs c t j fs->
  exists rhs,nth_error(snd(snd(nth c recs SourceTargetClasses.defaultRow)))j=Some rhs /\
  WellDenoted(em_cval nextModel)next phi base rhs /\
  SpineModel.Slots(interp(em_cval nextModel)next phi base rhs)(xs++fs) /\
  SpineModel.apps(interp(em_cval nextModel)next phi base rhs)(xs++fs)=
    step phi xs(c,(j,fs))(P.graph C(recursor phi xs)(predecessors phi xs(c,(j,fs)))).
Proof.
  intros next nextModel extension theta us xs c t j fs phi prefixFit cb index fits.
  destruct(SourceConstructedConstructorEntry.selected C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j cb(proj1 fits))
    as[cv[nf selected]].
  pose proof(SourceConstructedRawFieldFit.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c t j fs cb fits)as rawFit.
  destruct(SourceConstructedRuleInputs.checked C M H env old prior mode fuel decl raw q out result
    nested block recs g pre gens facts c j cv nf cb selected)as(rhs & rhsAt & rule & closed & prefixScope & prefixSupport).
  set(x:=GeneratedCallData.constructor g(passReading q)c j)in *.
  destruct(GeneratedLambdaReading.generated_parts _ _ _ _ _ _ rule)
    as[res[fvs[ws[ihs[opened[restored[generated[actualPos[ihmeta[actualSlot body]]]]]]]]]].
  assert(fieldCount:length fs=ctorNumFields x).
  { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _(rawFit fvs res opened))as count.
    rewrite ConstructorFieldInvariants.readFields_length,length_map in count.
    rewrite(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened))in count;exact count. }
  destruct(SourceConstructedRuleReading.read C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
    next nextModel extension theta us xs c t j fs cv nf prefixFit cb selected index fits fieldCount rawFit)
    as[rhs'[rhsAt' equation]].
  rewrite rhsAt in rhsAt';inversion rhsAt';subst rhs'.
  clear rhsAt'.
  destruct(SourceConstructedRuleSpine.slots C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
    next nextModel extension theta us xs c t j fs cv nf prefixFit cb selected index fits fieldCount rawFit)
    as[rhs'[rhsAt'[denoted slots]]].
  rewrite rhsAt in rhsAt';inversion rhsAt';subst rhs'.
  exists rhs;exact(conj rhsAt(conj denoted(conj slots equation))).
Qed.
Lemma scope:forall c rhs j,c<length recs->
  nth_error(snd(snd(nth c recs SourceTargetClasses.defaultRow)))j=Some rhs->
  StoredRuleScopes.Scope ks rhs.
Proof.
  intros c rhs j cb selected.
  destruct(nth c recs SourceTargetClasses.defaultRow)as[cv[major rhss]]eqn:row.
  assert(rowAt:nth_error recs c=Some(cv,(major,rhss)))by(rewrite <-row;apply nth_error_nth';exact cb).
  cbn[fst snd]in selected.
  pose proof(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as types.
  pose proof(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as rules.
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)types rules c cv major rhss rowAt)as[levels stored].
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules c cv major rhss rowAt)
    as[target[cvAt[targetAt[majorEq run]]]].
  pose proof(StoredRuleScopes.generated _ _ _ _ _ _ _ _ _ run)as scopes;rewrite levels in scopes.
  exact(proj1(Forall_forall _ _)scopes rhs(nth_error_In _ _ selected)).
Qed.
Theorem instance:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall theta us xs c t j fs,length us=length ks->
  let phi:=Level_substFn theta ks us in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  c<length recs->P.mem C t(indices phi xs c)->fitted phi xs c t j fs->
  exists rhs,nth_error(snd(snd(nth c recs SourceTargetClasses.defaultRow)))j=Some rhs /\
  forall rho,
  WellDenoted(em_cval nextModel)next theta rho(instantiateLevels ks us rhs) /\
  SpineModel.Slots(interp(em_cval nextModel)next theta rho(instantiateLevels ks us rhs))(xs++fs) /\
  SpineModel.apps(interp(em_cval nextModel)next theta rho(instantiateLevels ks us rhs))(xs++fs)=
    step phi xs(c,(j,fs))(P.graph C(recursor phi xs)(predecessors phi xs(c,(j,fs)))).
Proof.
  intros next nextModel extension theta us xs c t j fs levelCount phi prefixFit cb index fits.
  destruct(checked next nextModel extension theta us xs c t j fs prefixFit cb index fits)
    as[rhs[selected[denoted[slots equation]]]].
  destruct(scope c rhs j cb selected)as[bounded[closed levels]].
  exists rhs;split;[exact selected|intro rho].
  destruct(UniverseRuleReading.instantiated next nextModel ks us rhs levels levelCount theta rho)as[reading typing].
  assert(same:interp(em_cval nextModel)next phi rho rhs=interp(em_cval nextModel)next phi base rhs).
  { exact(interp_closed _ _ _ _ _ _ bounded). }
  split.
  - apply(proj2 typing);apply(proj2(WellDenoted_closed _ _ _ rhs rho base bounded));exact denoted.
  - unfold phi in same;rewrite reading,same;exact(conj slots equation).
Qed.
End Constructed.
End SourceConstructedRuleComputation.
Print Assumptions SourceConstructedRuleComputation.checked.
Print Assumptions SourceConstructedRuleComputation.instance.
