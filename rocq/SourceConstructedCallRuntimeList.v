(** The complete ordered IH value list in an actual generated RHS is
    exactly the predecessor-graph hypothesis list. Names, universe instances
    and future-environment readings are kept concrete throughout. *)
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
  GeneratedCallRuntimeList GeneratedCallCallees GeneratedCallSupport GeneratedCallRuntimeGrowth GeneratedSlotList FlatFieldTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallRuntimeList.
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
Theorem values:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall theta us xs c t j fs rhs fvs res ws ihs,
  let phi:=Level_substFn theta ks us in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  c<length recs->P.mem C t(indices phi xs c)->fitted phi xs c t j fs->length fs=ctorNumFields x->
  classGenRule g(classRecOf(readClasses(passReading q))gens)(map LParam ks)(GeneratedCallData.classOf(passReading q)c)x=Some rhs->
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  (forall row,In row(GeneratedSlotList.rows x)->Scoped(length(genPrefix g)+ctorNumFields x)(nth(fst row)ws defaultExpr))->
  Forall(GeneratedCallSupport.Supports envC)(GeneratedCallData.data g(passReading q)c j)->
  optionFilterMapM(GeneratedLambdaReading.ihGenerate g(classRecOf(readClasses(passReading q))gens)(map LParam ks)
    x fvs ws(GeneratedLambdaReading.prefixVars g(length(genPrefix g)))(length(genPrefix g)))
    (seq 0(ctorNumFields x))=Some ihs->
  map(fun ih=>interp(em_cval nextModel)next phi(HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))
    (readAt(length(genPrefix g)+ctorNumFields x)ih))ihs=
  GeneratedClassMinor.hypotheses C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base xs c j fs
    (P.graph C(recursor phi xs)(predecessors phi xs(c,(j,fs)))).
Proof.
  intros next nextModel extension theta us xs c t j fs rhs fvs res ws ihs phi x prefixFit cb index fits fieldCount
    rule opened restored scopes support generated.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(GeneratedCallCallees.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts)as[size callees].
  destruct(SourceConstructedParameterOpeners.checked C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts)as[paramCount paramVars].
  etransitivity.
  - exact(GeneratedCallRuntimeList.values C M H(em_cval nextModel)next phi g(passReading q)gens c j(map LParam ks)
      fvs res ws ihs size opened restored paramCount paramVars scopes generated
      (HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))).
  - unfold GeneratedClassMinor.hypotheses;apply map_ext_in;intros row listed.
    destruct(callees _ _ _ _ rule row listed)as[calleeBound name].
    destruct(nth(GeneratedCallData.callee row)recs SourceTargetClasses.defaultRow)as[cv[major rhss]]eqn:selected.
    assert(rowAt:nth_error recs(GeneratedCallData.callee row)=Some(cv,(major,rhss))).
    { rewrite <-selected;apply nth_error_nth';exact calleeBound. }
    cbn[fst]in name;rewrite name.
    pose proof(SourceConstructedRecursivePrefix.prefix C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime next nextModel extension
      (GeneratedCallData.callee row)cv major rhss rowAt theta us xs fs prefixFit)as recursive.
    rewrite fieldCount in recursive;unfold ST,phi,x in recursive|-*;rewrite recursive.
    assert(growth:SourceModelExtension.Holds envC(em_cval middle)next(em_cval nextModel)).
    { eapply SourceModelExtension.trans;[|exact extension];apply SourceModelExtension.grows.
      exact(SourceConstructedRecursorModel.growth C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime). }
    rewrite(GeneratedCallRuntimeGrowth.value C M H envC next(em_cval middle)(em_cval nextModel)growth phi row
      (proj1(Forall_forall _ _)support row listed)).
    rewrite FlatFieldTelescope.consList_append.
    exact(SourceConstructedHypothesisRuntime.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c t j fs cb index fits row listed).
Qed.
End Constructed.
End SourceConstructedCallRuntimeList.
Print Assumptions SourceConstructedCallRuntimeList.values.
