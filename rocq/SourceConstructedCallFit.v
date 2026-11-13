(** Recover the actual canonical runtime fits from a nonpoint graded
    application of a returned recursor, in any conservative future model. *)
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
  SourceConstructedRecursorTyping EnvExtend EnvironmentGrowth GrowingReading SourceConstructedRecursorModel SpineModel UnionRec.
From ConLeche Require Import SourceConstructedRecursorReading GeneratedClassSpineFit.
From ConLeche Require Import SourceConstructedRuntimeFit SourceRuntimeArguments StoredRecursorLayout
  SourceConstructedParameterOpeners GeneratedClassRuleSpine SourceProjectionTypes SemanticTelescopeSpine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallFit.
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
Local Abbreviation datum:=(SourceCanonicalClasses.datum own allBlocks envC recs).
Local Abbreviation member:=(SourceCanonicalClasses.member own allBlocks envC(passShape q)recs).
Local Abbreviation point phi:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation carrier phi:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Theorem call:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall theta rho us dep e,
  getAppFn e=EConst(cv_name cv)us->length(getAppArgs e)=InductiveBlocks.majorIdxAt(passShape q)c+1->
  WellDenoted(em_cval nextModel)next theta rho(readAt dep e)->
  interp(em_cval nextModel)next theta rho(readAt dep e)<>P.pt C M->
  let phi:=Level_substFn theta(cv_lparams cv)us in
  let read:=fun a=>interp(em_cval nextModel)next theta rho(readAt dep a)in
  let xs:=map read(firstn(InductiveBlocks.rulePrefixAt(passShape q)c)(getAppArgs e))in
  let is:=map read(skipn(InductiveBlocks.rulePrefixAt(passShape q)c)
    (firstn(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)))in
  let x:=read(nth(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)(EBVar 0))in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs /\
  GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is /\
  P.mem C x(P.app C M(carrier phi xs c)(point phi c is)).
Proof.
  intros next nextModel extension c cv major rhss row theta rho us dep e head count denoted nonpoint phi read xs is x.
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  destruct(StoredRecursorLayout.accepted _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)
    as[prefixLayout[majorLayout ordered]].
  destruct(SourceConstructedParameterOpeners.checked C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts)as[parameterCount parameterVars].
  assert(prefixCount:length xs=length pre).
  { unfold xs;rewrite length_map,length_firstn,count,majorLayout,prefixLayout.
    rewrite(GeneratedClassRuleSpine.prefix_length g pre
      (SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)parameterCount);lia. }
  assert(rawIndexCount:length is=majorNumIndices major).
  { unfold is;rewrite length_map,length_skipn,length_firstn,count,majorLayout;lia. }
  destruct(SourceRuntimeArguments.spine next(em_cval nextModel)theta dep rho e(cv_name cv)us
    (InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)head count ordered denoted)
    as[slots reading].
  change(SpineModel.Slots(interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us))(xs++is++[x]))in slots.
  change(interp(em_cval nextModel)next theta rho(readAt dep e)=
    SpineModel.apps(interp(em_cval nextModel)next theta rho(EConst(cv_name cv)us))(xs++is++[x]))in reading.
  rewrite reading in nonpoint.
  pose proof(SourceConstructedRecursorReading.future_constant C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
    next nextModel extension c cv major rhss row theta rho us)as named.
  pose proof(SourceConstructedRecursorTyping.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
    phi base c cv major rhss row)as typed.
  unfold ST in typed.
  rewrite(SourceConstructedCurriedType.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base c cv major rhss row)in typed.
  pose proof slots as formalSlots;pose proof nonpoint as formalNonpoint.
  unfold ST in named,formalSlots,formalNonpoint;rewrite named in formalSlots,formalNonpoint.
  pose proof(proj1(SemanticTelescopeSpine.piArgs_fit C M H(em_cval middle)envC phi
    (FlatTelescopeAccessibility.readFields 0 pre)base
    (fun values=>GeneratedClassRecursorValue.typeAt C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base(bound phi)values c)
    (value phi c)xs(is++[x])ltac:(rewrite ConstructorFieldInvariants.readFields_length;exact prefixCount)
    formalSlots formalNonpoint typed))as prefixFit.
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit)
    as[target[former[caps[targetAt[majorAt[found[name[levels[params[indices rest]]]]]]]]]].
  assert(indexCount:length is=length(StoredLfpDatum.indexFields(datum c)(member c)(SourceCanonicalClasses.levels envC recs phi c))).
  { rewrite <-indices;unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);exact rawIndexCount. }
  exact(SourceConstructedRuntimeFit.fits C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
    next nextModel extension c cv major rhss row theta rho us xs is x prefixCount indexCount slots nonpoint).
Qed.
End Constructed.
End SourceConstructedCallFit.
Print Assumptions SourceConstructedCallFit.call.
