(** The actual generated minor conclusion is exactly the canonical
    graph motive bound, using raw index and named constructor equations. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMinorBound.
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
Theorem checked:forall c t j fs,c<length recs->P.mem C t(indices c)->fitted c t j fs->forall fvs res,
  let target:=GeneratedCallData.classOf(passReading q)c in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res)->
  interp(em_cval middle)envC phi(HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))
    (readAt(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g target x fvs res))=
  bound(UnionRecursion.tagged C M c t(injection c j fs)).
Proof.
  intros c t j fs cb index fittedCaller fvs res target x opened.
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(member:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  pose(theta:=SourceCanonicalClasses.levels envC recs phi c).
  pose(frame:=SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
  pose proof fittedCaller as payload.
  change(StoredLfpDatum.Fits C M H datum theta frame(StoredLfpDatum.carrier C M H datum theta frame)t member j fs)in payload.
  destruct(SourceConstructedConstructorEntry.selected C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cb(proj1 payload))as[cv[nf selected]].
  destruct(SourceConstructedMinorSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[pos[meta[ty[slot[minorRun[tyScope[minorMember[declared[walked[args[ownMotive rest]]]]]]]]]]].
  fold target x in declared,walked,args,ownMotive.
  destruct ownMotive as[mpos[motive motiveBound]].
  pose proof(SourceConstructedRawFieldFit.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c t j fs cb fittedCaller fvs res opened)as rawFit.
  assert(fieldCount:length fs=ctorNumFields x).
  { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ rawFit)as count.
    rewrite ConstructorFieldInvariants.readFields_length,length_map,(proj1(openPisAtFvars_vars _ _ _ _ _ opened))in count;exact count. }
  assert(prefixCount:length xs=length(genPrefix g)).
  { rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit)as count.
    rewrite ConstructorFieldInvariants.readFields_length in count;exact count. }
  pose proof(GeneratedMinorConclusion.read C M H(em_cval middle)envC phi g target x(length(genPrefix g))fvs res mpos
    opened declared motive motiveBound args xs fs[]base prefixCount fieldCount)as reading.
  cbn[length HoleMonotonicity.consList]in reading;rewrite Nat.add_0_r in reading.
  pose proof(SourceConstructedRawResultIndices.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c t j fs cb fittedCaller fvs res opened)as resultIndices;
    fold datum member theta frame target x in resultIndices.
  pose proof(SourceConstructedConstructorApplication.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c t j fs cb fittedCaller)as constructor;
    fold target x in constructor.
  pose proof(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as clause;fold datum in clause.
  pose proof(SourceConstructedClassReading.bounded C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as memberBound;fold datum member in memberBound.
  pose proof(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as parameters;
    fold datum theta frame in parameters.
  destruct(StoredClassFamily.index_member C M H _ _ _ _ _ c t index)as[guard storedIndex].
  change(P.mem C t(StoredLfpDatum.indices C M H datum theta frame member))in storedIndex.
  pose proof(StoredFittedProjection.checked C M H datum(em_cval middle)clause theta frame parameters member t j fs memberBound storedIndex payload)as projected.
  assert(ctorEq:SpineModel.apps(interp(em_cval middle)envC phi(HoleMonotonicity.consList xs base)
        (EConst(cv_name(ctorVal x))(majorLevels(nth target(genClasses g)defaultMajor))))
        (GeneratedMajorReading.parameterValues C M H(em_cval middle)envC phi g target(length(genPrefix g))(HoleMonotonicity.consList xs base)++fs)=injection c j fs)by exact constructor.
  transitivity(SpineModel.apps(nth(genNumParams g+mpos)xs(P.pt C M))
    (GeneratedMinorConclusion.indices C M H(em_cval middle)envC phi g target(length(genPrefix g))(ctorNumFields x)res
      (HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))++
     [SpineModel.apps(interp(em_cval middle)envC phi(HoleMonotonicity.consList xs base)
        (EConst(cv_name(ctorVal x))(majorLevels(nth target(genClasses g)defaultMajor))))
        (GeneratedMajorReading.parameterValues C M H(em_cval middle)envC phi g target(length(genPrefix g))(HoleMonotonicity.consList xs base)++fs)])).
  - exact reading.
  - rewrite resultIndices,projected,ctorEq,GeneratedClassMinor.bound_tagged.
    unfold GeneratedClassMinor.motive,GeneratedClassMinor.arity.
    rewrite(GeneratedClassMinor.motive_selected C M g(passReading q)xs c mpos motive);reflexivity.
Qed.
End Constructed.
End SourceConstructedMinorBound.
Print Assumptions SourceConstructedMinorBound.checked.
