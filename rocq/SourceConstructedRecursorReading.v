(** Exact named recursor reading, including arbitrary universe arguments
    and future environments. Source applications use the installed model
    and the same universe substitution as the actual expression interpreter. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRecursorReading.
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
Theorem constant_read:forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall phi rho us,
  interp(em_cval model)finalEnv phi rho(EConst(cv_name cv)us)=value(Level_substFn phi(cv_lparams cv)us)c.
Proof.
  intros c cv major rhss row phi rho us.
  destruct(SourceConstructedRecursorModel.entries C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime c(cv,(major,rhss))row)as[found assigned].
  unfold SourceConstructedRecursorModel.finalEnv in found;cbn[fst snd]in found,assigned.
  cbn[interp];rewrite found;cbn[SourceConstructedRecursorModel.info toConstantVal fst snd].
  exact(assigned(Level_substFn phi(cv_lparams cv)us)).
Qed.
Theorem future_constant:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall phi rho us,
  interp(em_cval nextModel)next phi rho(EConst(cv_name cv)us)=value(Level_substFn phi(cv_lparams cv)us)c.
Proof.
  intros next nextModel extension c cv major rhss row phi rho us.
  destruct(SourceConstructedRecursorModel.entries C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime c(cv,(major,rhss))row)as[found assigned].
  unfold SourceConstructedRecursorModel.finalEnv in found;cbn[fst snd]in found,assigned.
  pose proof(SourceModelExtension.lookup _ _ _ _ extension _ _ found)as lookup.
  cbn[interp];rewrite lookup;cbn[SourceConstructedRecursorModel.info toConstantVal fst snd].
  rewrite(SourceModelExtension.leaf _ _ _ _ extension _ _ found);exact(assigned _).
Qed.
Theorem application:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall phi rho us args,
  interp(em_cval nextModel)next phi rho(mkAppN(EConst(cv_name cv)us)args)=
  SpineModel.apps(value(Level_substFn phi(cv_lparams cv)us)c)(map(interp(em_cval nextModel)next phi rho)args).
Proof.
  intros next nextModel extension c cv major rhss row phi rho us args.
  rewrite SpineModel.interp_apps;rewrite(future_constant next nextModel extension c cv major rhss row phi rho us);reflexivity.
Qed.
Local Abbreviation point phi:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation carrier phi:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation decoding phi:=(GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation predecessors phi:=(GeneratedClassRecursorValue.predecessors C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base).
Definition recursor phi:=GeneratedClassRecursorValue.recursor C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base
  (Level_eval phi(genElim g))(bound phi)(step phi).
Theorem full_rule:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall phi rho us xs is x e,
  let psi:=Level_substFn phi(cv_lparams cv)us in
  HoleMonotonicity.SpineFit(em_cval middle)envC psi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs psi base xs c is->
  P.mem C x(P.app C M(carrier psi xs c)(point psi c is))->
  decoding psi xs(UnionRecursion.tagged C M c(point psi c is)x)e->
  SpineModel.apps(interp(em_cval nextModel)next phi rho(EConst(cv_name cv)us))(xs++is++[x])=
    step psi xs e(P.graph C(recursor psi xs)(predecessors psi xs e)).
Proof.
  intros next nextModel extension c cv major rhss row phi rho us xs is x e psi prefixFit indexFit majorFit decoded.
  rewrite(future_constant next nextModel extension c cv major rhss row phi rho us).
  exact(SourceConstructedCurriedGraph.full_rule C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts psi base(Level_eval psi(genElim g))
    (bound psi)(step psi)
    (fun ys fit=>SourceConstructedClassBound.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts psi base ys fit)
    (steps psi)(regime psi)c xs is x e prefixFit indexFit majorFit decoded).
Qed.
End Constructed.
End SourceConstructedRecursorReading.
Print Assumptions SourceConstructedRecursorReading.future_constant.
Print Assumptions SourceConstructedRecursorReading.application.
Print Assumptions SourceConstructedRecursorReading.full_rule.
