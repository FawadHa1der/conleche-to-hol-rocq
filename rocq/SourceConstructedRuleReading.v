(** Complete actual generated RHS evaluation as the concrete graph step.
    The constructor raw-field fit is isolated for the stored-domain bridge;
    all names, slots, scopes, IHs and extension readings are source-derived. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRuleReading.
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
Theorem read:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval model)next(em_cval nextModel)->
  forall theta us xs c t j fs cv nf,
  let phi:=Level_substFn theta ks us in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  c<length recs->nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)->
  P.mem C t(indices phi xs c)->fitted phi xs c t j fs->length fs=ctorNumFields x->
  (forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res)->
    HoleMonotonicity.SpineFit(em_cval middle)envC phi(HoleMonotonicity.consList xs base)
      (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD fvs))fs)->
  exists rhs,nth_error(snd(snd(nth c recs SourceTargetClasses.defaultRow)))j=Some rhs /\
  SpineModel.apps(interp(em_cval nextModel)next phi base rhs)(xs++fs)=
    step phi xs(c,(j,fs))(P.graph C(recursor phi xs)(predecessors phi xs(c,(j,fs)))).
Proof.
  intros next nextModel extension theta us xs c t j fs cv nf phi x prefixFit cb selected index fits fieldCount rawFit.
  destruct(SourceConstructedRuleInputs.checked C M H env old prior mode fuel decl raw q out result
    nested block recs g pre gens facts c j cv nf cb selected)as(rhs & rhsAt & rule & closed & prefixScope & prefixSupport).
  destruct(SourceConstructedMinorSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j cv nf cb selected)
    as(pos & meta & ty & slot & minor & tyScope & member & declared & walked & arguments & ownMotive & rowMotives & position & supported).
  destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ minor)as(fvs & res & ws & types & opened & restored & typesRun & tyShape).
  destruct(SourceConstructedMinorScopes.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j cv nf cb selected)
    as(ty' & fvs' & res' & ws' & types' & minor' & opened' & restored' & typesRun' & binderScopes & conclusionScope & member' & declared' & wsScope & rowScopes).
  rewrite opened in opened';inversion opened';subst fvs' res';rewrite restored in restored';inversion restored';subst ws'.
  assert(walkedScopes:forall vs tail walks,
    openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(vs,tail)->
    targetPiDomsWith vs(ctorWalked x)=Some walks->
    forall row,In row(GeneratedSlotList.rows x)->Scoped(length(genPrefix g)+ctorNumFields x)(nth(fst row)walks defaultExpr)).
  { intros vs tail walks openRun restoreRun[i[target tele]]inside;unfold x in openRun,restoreRun.
    rewrite opened in openRun;inversion openRun;subst vs tail;rewrite restored in restoreRun;inversion restoreRun;subst walks.
    apply In_nth_error in inside as[l rowAt];destruct(rowScopes l i target tele rowAt)
      as(domains & indices' & parts & scope & fieldScope & motiveScope);exact scope. }
  destruct(SourceConstructedParameterOpeners.checked C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts)as[paramCount paramVars].
  assert(prefixRun:prefixBinders g=Some(genPrefix g)).
  { rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts). }
  destruct(GeneratedClassRuleReading.rule_read C M H(em_cval nextModel)next phi g
    (classRecOf(readClasses(passReading q))gens)(map LParam ks)(GeneratedCallData.classOf(passReading q)c)x rhs
    rule closed prefixRun paramCount paramVars prefixScope declared walkedScopes)
    as(actualPos & ihmeta & actualFields & actualResult & actualWalks & ihs & actualSlot & actualOpen & actualRestored & generated & reading).
  unfold x in actualOpen,actualRestored.
  rewrite opened in actualOpen;inversion actualOpen;subst actualFields actualResult.
  rewrite restored in actualRestored;inversion actualRestored;subst actualWalks.
  assert(actualPos=pos).
  { apply(proj1(MinorSlotFacts.minor_unique(passReading q)(GeneratedCallData.classOf(passReading q)c)
      (cv_name(ctorVal x))pos meta slot actualPos ihmeta
      ltac:(rewrite <-(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact actualSlot))). }
  subst actualPos.
  assert(growth:SourceModelExtension.Holds envC(em_cval middle)next(em_cval nextModel)).
  { eapply SourceModelExtension.trans;[|exact extension];apply SourceModelExtension.grows.
    exact(SourceConstructedRecursorModel.growth C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime). }
  assert(futureFit:HoleMonotonicity.SpineFit(em_cval nextModel)next phi base
    (FlatTelescopeAccessibility.readFields 0(genPrefix g++map fvarTypeD fvs))(xs++fs)).
  { rewrite GeneratedRecursorLevels.readFields_append.
    apply(proj1(InductiveValueTransfer.spineFit_transfer C M H(em_cval middle)(em_cval nextModel)envC next phi phi _
      ltac:(intros e inside frame;apply in_app_iff in inside as[inside|inside];symmetry;
        apply(ReadNameSupport.reading (em_cval middle)(em_cval nextModel)envC next
          (SourceModelExtension.lookup _ _ _ _ growth)(SourceModelExtension.values _ _ _ _ growth));
        [exact(prefixSupport e inside)|
         rewrite tyShape in supported;destruct(GeneratedCallSupport.telescope _ _ _ _ supported)as[support _];
         apply Forall_app in support as[rawSupport _];
         exact(proj1(Forall_forall _ _)(GeneratedCallSupport.fields _ envC(length(genPrefix g))rawSupport)e inside)])
      (xs++fs)base base ltac:(intros i;reflexivity))).
    apply GeneratedRuleDomains.append_fit.
    - rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact prefixFit.
    - exact(rawFit fvs res opened). }
  assert(prefixCount:length xs=length(genPrefix g)).
  { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ prefixFit)as count.
    rewrite ConstructorFieldInvariants.readFields_length in count.
    rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact count. }
  exists rhs;split;[exact rhsAt|].
  etransitivity;[exact(reading xs fs base prefixCount fieldCount futureFit)|].
  pose proof(SourceConstructedCallRuntimeList.values C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime next nextModel extension
    theta us xs c t j fs rhs fvs res ws ihs prefixFit cb index fits fieldCount rule opened restored
    (walkedScopes fvs res ws opened restored)
    (SourceConstructedCallSupport.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j cv nf cb selected)generated)as hypotheses.
  unfold ST,phi,x in hypotheses|-*;rewrite hypotheses.
  unfold GeneratedClassMinor.stepAt;cbn[fst snd];f_equal.
  symmetry;apply(GeneratedClassMinor.minor_selected C M g(passReading q)xs c j pos meta).
  rewrite(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact slot.
Qed.
End Constructed.
End SourceConstructedRuleReading.
Print Assumptions SourceConstructedRuleReading.read.
