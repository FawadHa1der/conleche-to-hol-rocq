(** The accepted Prop-to-Type branch has unique actual class decoding.
    Source elimination guards reduce every returned class to the newly
    constructed singleton family, whose raw field checks determine payloads. *)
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
From ConLeche Require Import SourceConstructedMinorScopes SourceConstructedMinorSelection SourceConstructedRawFieldFit SourceConstructedHypothesisDomain GeneratedRowMotive FlatFieldTelescope GeneratedCallRun GeneratedMinorApplication GeneratedCallCallees GeneratedClassHypothesis NestedNodeCalls.
From ConLeche Require Import SourceConstructedRawResultIndices SourceConstructedConstructorApplication StoredFittedProjection UnionRec.
From ConLeche Require Import SourceConstructedMinorApplication SourceConstructedMinorBound GeneratedClassRecursorValue NestedClassInd.
From ConLeche Require Import NestedStoredSingleton SourceReturnedSingletonGuard SourceConstructedClassUniverse.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassSingleton.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck OpenTyping OpenSyntaxFacts FlatPositivityMono.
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
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation fitted:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation point:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation calls:=(GeneratedCallData.Calls C M H(em_cval middle)envC phi point base(GeneratedCallData.data g(passReading q))xs).
Local Abbreviation bound:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi xs).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Local Abbreviation step:=(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base xs).
Theorem fitted_unique:Level_eval phi(genElim g)<>0->Level_eval phi(InductiveBlocks.bs_resSort(passShape q))=0->
  forall c t j fs j' fs',c<length recs->P.mem C t(indices c)->fitted c t j fs->fitted c t j' fs'->j=j'/\fs=fs'.
Proof.
  intros output zero c t j fs j' fs' cb index payload payload'.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(SourceReturnedSingletonGuard.initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts phi output zero)
    as[large[size[notNested[count ownClasses]]]].
  destruct(SourceReturnedSingletonGuard.returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts phi output zero c cb)as[k ownMajor].
  pose proof(proj2(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb))as bounded.
  pose proof(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as parameters.
  pose proof(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as universe.
  destruct(StoredClassFamily.index_member C M H _ _ _ _ _ c t index)as[guard inside].
  change(StoredLfpDatum.Fits C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)
    (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c)
    (StoredLfpDatum.carrier C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)
      (SourceCanonicalClasses.levels envC recs phi c)
      (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c))t
    (SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c)j fs)in payload.
  change(StoredLfpDatum.Fits C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)
    (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c)
    (StoredLfpDatum.carrier C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)
      (SourceCanonicalClasses.levels envC recs phi c)
      (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c))t
    (SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c)j' fs')in payload'.
  unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum,
    SourceCanonicalClasses.levels,SourceTargetClasses.levels,
    SourceCanonicalClasses.member,SourceTargetClasses.member in bounded,parameters,universe,inside,payload,payload'.
  rewrite ownMajor in bounded,parameters,universe,inside,payload,payload'.
  apply(NestedStoredSingleton.unique C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta large count phi _ ltac:(rewrite universe;exact zero)parameters
    _ bounded t inside j fs j' fs' payload payload').
Qed.
Theorem decoding_unique:Level_eval phi(genElim g)<>0->Level_eval phi(InductiveBlocks.bs_resSort(passShape q))=0->
  forall u e e',GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs u e->
  GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs u e'->e=e'.
Proof.
  intros output zero u[c[j fs]][c'[j' fs']][cb[jb[t[index[payload equal]]]]][cb'[jb'[t'[index'[payload' equal']]]]].
  cbn[fst snd]in *.
  assert(same:UnionRecursion.tagged C M c t(injection c j fs)=UnionRecursion.tagged C M c' t'(injection c' j' fs'))by(congruence).
  apply(UnionRecursion.tagged_inj C M H)in same as[cc[tt ii]];subst c' t'.
  destruct(fitted_unique output zero c t j fs j' fs' cb index payload payload')as[jj ff];subst j' fs';reflexivity.
Qed.
End Constructed.
End SourceConstructedClassSingleton.
Print Assumptions SourceConstructedClassSingleton.decoding_unique.
