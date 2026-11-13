(** Actual recursive-call prefixes read the installed recursor at the
    normalized universe assignment of the firing rule. Declaration-local
    substitution is idempotent, including unused or repeated level names. *)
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
  GeneratedPrefixReading GeneratedLambdaReading UniverseRuleReading StoredRuleScopes GeneratedRecursorLevels.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRecursivePrefix.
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
Lemma levels:forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->cv_lparams cv=ks.
Proof.
  intros c cv major rhss row.
  exact(proj1(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)).
Qed.
Theorem constant:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall theta us rho,
  let phi:=Level_substFn theta ks us in
  interp(em_cval nextModel)next phi rho(EConst(cv_name cv)(map LParam ks))=value phi c.
Proof.
  intros next nextModel extension c cv major rhss row theta us rho phi.
  etransitivity.
  - exact(SourceConstructedRecursorReading.future_constant C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime
      next nextModel extension c cv major rhss row phi rho(map LParam ks)).
  - rewrite(levels c cv major rhss row).
    apply(SourceConstructedRecursorValue.congruent C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base).
    + intro n;apply UniverseRuleReading.restricted_identity.
    + apply nth_error_Some;rewrite row;discriminate.
Qed.
Theorem prefix:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall theta us xs fields,
  let phi:=Level_substFn theta ks us in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  interp(em_cval nextModel)next phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList xs base))
    (readAt(length(genPrefix g)+length fields)
      (mkAppN(EConst(cv_name cv)(map LParam ks))(GeneratedLambdaReading.prefixVars g(length(genPrefix g)))))=
  atPrefix phi xs c.
Proof.
  intros next nextModel extension c cv major rhss row theta us xs fields phi fit.
  pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit)as count.
  rewrite ConstructorFieldInvariants.readFields_length in count.
  destruct(SourceConstructedParameterOpeners.checked C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts)as[paramCount paramVars].
  unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,map_map.
  change(SpineModel.apps(interp(em_cval nextModel)next phi
    (HoleMonotonicity.consList fields(HoleMonotonicity.consList xs base))(EConst(cv_name cv)(map LParam ks)))
    (map(fun e=>interp(em_cval nextModel)next phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList xs base))
      (readAt(length(genPrefix g)+length fields)e))(GeneratedLambdaReading.prefixVars g(length(genPrefix g))))=atPrefix phi xs c).
  rewrite(constant next nextModel extension c cv major rhss row theta us).
  pose proof(GeneratedPrefixReading.prefix_values C M H(em_cval nextModel)next phi g(length(genPrefix g))
    paramCount paramVars xs fields base ltac:(rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact count))as prefixValues.
  unfold ST in prefixValues|-*;rewrite prefixValues.
  unfold SourceConstructedRecursorValue.value;apply GeneratedClassRecursorValue.prefix_app;exact fit.
Qed.
End Constructed.
End SourceConstructedRecursivePrefix.
Print Assumptions SourceConstructedRecursivePrefix.constant.
Print Assumptions SourceConstructedRecursivePrefix.prefix.
