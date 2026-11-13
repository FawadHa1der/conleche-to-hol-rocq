(** Prepared majors agree in the actual constructed carrier, including
    the proof universe, once the executed certificates establish membership. *)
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
From ConLeche Require Import StoredClassPresentation SourceConstructedClassUniverse IndexedCtor.
From ConLeche Require Import LfpMajorAgreement SourceClaims SourceComparisonValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCarrierAgreement.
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
Local Abbreviation datum:=(SourceCanonicalClasses.datum own allBlocks envC recs).
Local Abbreviation levels:=(SourceCanonicalClasses.levels envC recs phi).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation member:=(SourceCanonicalClasses.member own allBlocks envC(passShape q)recs).
Local Abbreviation guard:=(SourceCanonicalClasses.guard C M H own(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Local Definition clauses:=SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts.
Local Definition bounds:=SourceConstructedClassReading.bounded C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts.
Local Definition parameters c cb (_:guard c):=SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit.
Theorem injection_mem:forall c t j fs,c<length recs->P.mem C t(indices c)->fitted c t j fs->
  P.mem C(injection c j fs)(P.app C M(carrier c)t).
Proof.
  exact(StoredClassFamily.injection_mem C M H datum levels frame member guard(em_cval middle)(length recs)
    clauses bounds parameters TupleExt TreeMeta).
Qed.
Theorem reading:forall next(nextModel:EnvModel next)theta c t dep major prepared gamma rho,
  c<length recs->P.mem C t(indices c)->
  SourceClaims.Red next nextModel theta dep major prepared->
  SourceComparisonValues.Ready next nextModel theta dep gamma rho major->
  Sat(em_cval nextModel)next theta gamma rho->
  P.mem C(interp(em_cval nextModel)next theta rho(readAt dep major))(P.app C M(carrier c)t)->
  P.mem C(interp(em_cval nextModel)next theta rho(readAt dep prepared))(P.app C M(carrier c)t)->
  interp(em_cval nextModel)next theta rho(readAt dep major)=interp(em_cval nextModel)next theta rho(readAt dep prepared).
Proof.
  intros next nextModel theta c t dep major prepared gamma rho cb index red ready saturated original reconstructed.
  destruct(StoredClassFamily.index_member C M H datum levels frame member guard c t index)as[valid rawIndex].
  exact(LfpMajorAgreement.reading C M H(StoredLfpDatum.level(datum c)(levels c))(StoredLfpDatum.width(datum c))
    (StoredLfpDatum.indices C M H(datum c)(levels c)(frame c))(StoredLfpDatum.operator(datum c)(levels c)(frame c))
    next nextModel theta(member c)t dep major prepared gamma rho(bounds c cb)rawIndex red ready saturated original reconstructed).
Qed.
End Constructed.
End SourceConstructedCarrierAgreement.
Print Assumptions SourceConstructedCarrierAgreement.reading.
