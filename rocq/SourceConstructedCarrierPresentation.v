(** Actual generated carrier members expose fitted stored constructors;
    positive decoded injections recover the actual selected raw payload. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCarrierPresentation.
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
Theorem presentation:forall c t x,c<length recs->P.mem C t(indices c)->P.mem C x(P.app C M(carrier c)t)->
  exists j fs,fitted c t j fs /\x=injection c j fs.
Proof.
  exact(StoredClassPresentation.presentation C M H datum levels frame member guard(em_cval middle)(length recs)
    clauses bounds parameters TupleExt TreeMeta).
Qed.
Theorem nonpoint:forall c t x,c<length recs->P.mem C t(indices c)->
  Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0->P.mem C x(P.app C M(carrier c)t)->x<>P.pt C M.
Proof.
  intros c t x cb index positive value.
  apply(StoredClassPresentation.nonpoint C M H datum levels frame member guard(em_cval middle)(length recs)
    clauses bounds parameters TupleExt TreeMeta c t x cb index);[|exact value].
  rewrite(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit);exact positive.
Qed.
Theorem own_proper:forall c m t x,c<length recs->majorMember(SourceTargetClasses.major recs c)=Some m->
  P.mem C t(indices c)->Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0->
  P.mem C x(P.app C M(carrier c)t)->x<>P.empty C M /\x<>P.pt C M.
Proof.
  intros c m t x cb ownMajor index positive value.
  split;[|exact(nonpoint c t x cb index positive value)].
  destruct(presentation c t x cb index value)as[j[fs[payload equal]]].
  assert(level:StoredLfpDatum.level(datum c)(levels c)=Level_eval phi(ctxSort ctx)).
  { unfold SourceCanonicalClasses.datum,SourceCanonicalClasses.levels,SourceTargetClasses.datum,SourceTargetClasses.levels.
    rewrite ownMajor;reflexivity. }
  assert(ownPositive:Level_eval phi(ctxSort ctx)<>0).
  { rewrite <-level,(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit);exact positive. }
  assert(injected:injection c j fs=IndexedConstructors.injection C M(Level_eval phi(ctxSort ctx))j fs).
  { unfold SourceCanonicalClasses.injection,SourceTargetClasses.injection,StoredClassFamily.injection,
      SourceTargetClasses.datum,SourceTargetClasses.levels;rewrite ownMajor;reflexivity. }
  rewrite equal,injected;destruct(Level_eval phi(ctxSort ctx));[contradiction|apply(P.kpair_ne_empty M H)].
Qed.
Theorem decode_selected:forall c t j cv nf fs,c<length recs->P.mem C t(indices c)->
  Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0->
  nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)->length fs=nf->
  P.mem C(injection c j fs)(P.app C M(carrier c)t)->fitted c t j fs.
Proof.
  intros c t j cv nf fs cb index positive selected count value.
  apply(StoredClassPresentation.decode_positive C M H datum levels frame member guard(em_cval middle)(length recs)
    clauses bounds parameters TupleExt TreeMeta c t j fs cb index);[| | |exact value].
  - rewrite(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit);exact positive.
  - rewrite <-(proj2(SourceConstructedConstructorEntry.container C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c cb)).
    apply nth_error_Some;rewrite selected;discriminate.
  - destruct(SourceConstructedConstructorEntry.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)as[entry args].
    destruct(StoredConstructorReading.canonical C M H(datum c)envC(member c)j cv _ nf entry)as[crest[canon[free readings]]].
    rewrite(proj1(proj2(readings(levels c))));exact count.
Qed.
End Constructed.
End SourceConstructedCarrierPresentation.
Print Assumptions SourceConstructedCarrierPresentation.decode_selected.
