(** Actual generated minor constructor applications denote the canonical
    stored injection, including restricted universe evaluation. *)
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
  GeneratedMotiveReading RecursiveHypothesis TupleTower SourceClassPoint StoredClassFamily OpenSyntaxFacts.
From ConLeche Require Import SourceConstructedGeneratedReading GeneratedClassMinor GeneratedPrefixValues MotiveSlotFacts ClassFieldBounds
  FlatConstructorInstall NestedFrameCrest CachedStoredFrames CrestReading SpineModel GeneratedCallData.
From ConLeche Require Import SourceReturnedConstructorLookup SourceReturnedConstructorExecution GeneratedMinorNameSelection ClassMotiveOrder ClassCtorFacts ClassCanonicalEntry SourcePassTableScope InductiveStageScopes CachedBlockStatic SourceScopes SourceConstants AcceptedRecursorStages ContainerCtorLookup.
From ConLeche Require Import SourceConstructedMinorInputs GeneratedMinorPrefix GeneratedMinorInputScopes GeneratedMinorReading GeneratedMinorConclusion RecursorBatchFacts U4Slots GeneratedPrefixClosed GeneratedSlotList GeneratedRuleDomains GeneratedMinorNameSupport ResolvedBlockValues ReadNameSupport.
From ConLeche Require Import StoredConstructorReading StoredCtorCoverage SourceOutsideClassMetadata NestedContextReindex.
From ConLeche Require Import SourceConstructedConstructorEntry SourceConstructedConstructorSpecialization StoredGeneratedConstructorFields StoredUniverseCarrier StoredParameterLevels StoredClassFamily.
From ConLeche Require Import StoredConstructorApplication SourceLevelInstance.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedConstructorApplication.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V).
Hypothesis fit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation fitted:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Theorem checked:forall c t j fs,c<length recs->fitted c t j fs->
  let target:=GeneratedCallData.classOf(passReading q)c in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  SpineModel.apps(interp(em_cval middle)envC phi(HoleMonotonicity.consList xs base)
    (EConst(cv_name(ctorVal x))(majorLevels(nth target(genClasses g)defaultMajor))))
    (GeneratedMajorReading.parameterValues C M H(em_cval middle)envC phi g target(length(genPrefix g))
      (HoleMonotonicity.consList xs base)++fs)=
  SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi c j fs.
Proof.
  intros c t j fs cb payload target x.
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(member:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  pose(theta:=SourceCanonicalClasses.levels envC recs phi c).
  pose(frame:=SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
  change(StoredLfpDatum.Fits C M H datum theta frame(StoredLfpDatum.carrier C M H datum theta frame)t member j fs)in payload.
  destruct(SourceConstructedConstructorEntry.selected C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cb(proj1 payload))
    as[cv[nf selected]].
  destruct(SourceConstructedConstructorEntry.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[entry parameterCount].
  fold datum member in entry.
  destruct(SourceConstructedConstructorSpecialization.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[specialization equal].
  pose(psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels(SourceTargetClasses.major recs c))).
  assert(same:forall n,theta n=psi n)by(intro n;symmetry;exact(equal n)).
  pose proof(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  fold datum member in recorded,bounded.
  pose proof(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as clause;fold datum in clause.
  pose proof(SourceSignedContext.syntax C M H _ _ _ currentSigned datum recorded)as syntax.
  pose proof(SourceSignedContext.level_syntax C M H _ _ _ currentSigned datum recorded)as levelSyntax.
  pose proof(SourceSignedContext.levels C M H _ _ _ currentSigned datum recorded)as levels.
  pose proof(SourceSignedContext.signatures C M H _ _ _ currentSigned datum recorded)as signature.
  pose proof(StoredConstructorReading.names C M H datum envC
    (SourceSignedContext.readings C M H _ _ _ currentSigned datum recorded))as names.
  assert(frozenValues:forall n a b,(forall k,a k=b k)->StoredLfpDatum.frozenValues datum n a=StoredLfpDatum.frozenValues datum n b).
  { intros n a b congruent;exact(StoredLevelSyntax.frozen_values datum a b(levelSyntax a b congruent)n). }
  pose proof(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as parameters;
    fold datum theta frame in parameters.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c j cv nf cb selected)
    as[targetBound[majorAt[ctorAt[ctorRun[ctorValue[ctorCount generated]]]]]].
  fold target x in majorAt,ctorAt,ctorRun,ctorValue,ctorCount.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
    as[other[otherBound[otherAt[otherMajor rest]]]].
  assert(other=target)by(unfold target,GeneratedCallData.classOf;exact(eq_sym(nth_error_nth _ _ 0 otherAt)));subst other.
  pose proof(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as prefixValue.
  assert(valuesCount:length xs=length(genPrefix g)).
  { rewrite prefixValue;pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit)as count.
    rewrite ConstructorFieldInvariants.readFields_length in count;exact count. }
  destruct(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as[enough restContext].
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)))))as np.
  destruct(SourceConstructedGeneratedFrame.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target(length(genPrefix g))
    cb fit otherAt ltac:(rewrite <-valuesCount,<-np;exact enough)ltac:(lia))as[argsScope frameEqual].
  rewrite <-valuesCount,firstn_all in frameEqual.
  set(ps:=GeneratedMajorReading.parameterValues C M H(em_cval middle)envC phi g target(length(genPrefix g))
    (HoleMonotonicity.consList xs base)).
  rewrite valuesCount in frameEqual;fold ps frame in frameEqual.
  assert(psCount:length ps=majorNumParams(SourceTargetClasses.major recs c)).
  { unfold ps,GeneratedMajorReading.parameterValues;rewrite length_map,<-majorAt;exact parameterCount. }
  assert(sat:StoredLfpDatum.ParameterSat C M H datum psi frame).
  { rewrite frameEqual;apply(StoredParameterLevels.checked C M H datum(em_cval middle)clause signature levelSyntax frozenValues
      member theta psi ps base bounded same).
    - destruct(StoredConstructorReading.canonical C M H datum envC member j cv _ nf entry)as[crest[canon[free readings]]].
      rewrite(proj1(readings theta));exact psCount.
    - rewrite <-frameEqual;exact parameters. }
  pose proof(proj1(StoredUniverseCarrier.fitted C M H datum(em_cval middle)clause levelSyntax frozenValues theta psi same
    frame parameters sat t member j fs)payload)as transported.
  pose proof(StoredConstructorReading.lookup C M H datum envC member j cv _ nf entry)as lookup.
  pose proof(ContainerCtorLookup.found_name envC _ _ lookup)as named;change(cv_name cv=StoredLfpDatum.constructorName datum member j)in named.
  assert(cvLookup:Env_find envC(cv_name cv)=Some(CICtor cv(majorNumParams(SourceTargetClasses.major recs c))nf))by(rewrite named;exact lookup).
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[target'[former[caps[targetAt[majorAt'[found[name[arity[params[indices[formerType oldlevels]]]]]]]]]]].
  fold datum member in found.
  destruct(StoredConstructorReading.common_levels C M H datum envC member j cv _ nf entry member bounded)
    as[former'[caps'[found' common]]].
  rewrite found in found';inversion found';subst former' caps'.
  assert(arity':length(majorLevels(SourceTargetClasses.major recs c))=length(cv_lparams cv))by(rewrite <-common;exact arity).
  change(SpineModel.apps(interp(em_cval middle)envC phi(HoleMonotonicity.consList xs base)
    (EConst(cv_name(ctorVal x))(majorLevels(nth target(genClasses g)defaultMajor))))(ps++fs)=
      StoredLfpDatum.injection datum theta member j fs).
  rewrite ctorValue,<-majorAt.
  pose proof(SourceLevelInstance.constant(em_cval middle)envC(@em_cval_congr V ST envC middle)(cv_name cv)_ cvLookup
    (cv_lparams cv)eq_refl(majorLevels(SourceTargetClasses.major recs c))phi(HoleMonotonicity.consList xs base)arity')as instance.
  transitivity(SpineModel.apps(interp(em_cval middle)envC psi(HoleMonotonicity.consList xs base)
    (EConst(cv_name cv)(map LParam(cv_lparams cv))))(ps++fs)).
  - exact(f_equal(fun v=>SpineModel.apps v(ps++fs))instance).
  -
  transitivity(StoredLfpDatum.injection datum psi member j fs).
    + exact(StoredConstructorApplication.checked C M H envC(em_cval middle)datum(@em_cval_congr V ST envC middle)
      clause signature syntax levels names member j cv _ nf entry bounded(proj1 payload)psi base ps fs psCount
      ltac:(rewrite <-frameEqual;exact sat)ltac:(rewrite <-frameEqual;exact(proj1(proj2 transported)))_).
    + symmetry;exact(StoredUniverseCarrier.injection C M H datum(em_cval middle)clause levelSyntax theta psi same member j fs).
Qed.
End Constructed.
End SourceConstructedConstructorApplication.
Print Assumptions SourceConstructedConstructorApplication.checked.
