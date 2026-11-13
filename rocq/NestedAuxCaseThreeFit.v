(** Actual auxiliary case-three firing constructs the exact stored
    payload and future constructor value from the executed certificates. *)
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
  SourceConstructedRecursorTyping EnvExtend EnvironmentGrowth GrowingReading SourceConstructedNamedRecursor.
From ConLeche Require Import SourceConstructedClassStep SourceConstructedRecursorModel NestedRecursorTableModel
  NestedBlockData SourceDataInvariant.
From ConLeche Require Import SourceConstructedActualRecursorModel.
From ConLeche Require Import SourceAssignedRuleEquation SourceAssignedCallFit SourceAssignedRecursorReading SpineModel.
From ConLeche Require Import SourceConstructedActualRuntime SourceConstructedCarrierPresentation SourceConstructedClassGuard
  NestedOwnRuleOrigins NestedRuntimeConstructor StoredRhsScopeInstall CachedStoredFrames SourceClaims SourceRuntimeArguments
  SourcePreparedRuleContext SourceComparisonValues SourceIotaCertificates SourceSpines SourceFrame SourceContext
  NonpointRuleSource StoredRecursorLayout SourceConstructedClassUniverse IndexedCtor.
From ConLeche Require Import StoredPlainFirePayload StoredRuntimeResultIndices StoredCaseThreeIndex StoredIndexVectorFit
  StoredRuntimeConstructorApplication SourceConstructedConstructorEntry NestedFinalReadings ConstructorGroupFacts CtorCheckFacts StoredRuleScopes
  GeneratedRecursorLevels PlainFireUniverse IotaExecution SourceFramedReading StoredConstructorReading StoredConstructorRawFields.
From ConLeche Require Import StoredComparedCaseThreeFit SourceConstructedFirePins SourceConstructedFireUniverse
  StoredRuleOrigins ContainerConstructorResult ContainerCtorLookup NestedContextReindex IotaRunFacts SourceConstructedConstructorUniverse.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAuxCaseThreeFit.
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
Local Abbreviation nested:=(blockNestedBit(passShape q)(passKinds q)).
Local Abbreviation block:=decl.
Variables(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Variable base:nat->V.
Local Abbreviation value:=(SourceConstructedRecursorValue.value C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta recs g pre base).
Local Abbreviation bound phi:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi).
Local Abbreviation step phi:=(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base).
Definition recursor:=SourceConstructedActualRecursorModel.model C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base.
Local Abbreviation recEnv:=(consBlockRecsT(Env_find envC)(passShape q)0 recs envC).
Theorem recursor_growth:EnvironmentGrowth.Grows envC(em_cval middle)recEnv(em_cval recursor).
Proof. exact(SourceConstructedActualRecursorModel.growth C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base). Qed.
Hypothesis generated:genRecCheck(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)decl=ret recs.
Definition model:EnvModel out:=NestedRecursorTableModel.model C M H env old mode fuel decl raw q out result recs generated recursor.
Theorem extension:SourceModelExtension.Holds recEnv(em_cval recursor)out(em_cval model).
Proof. exact(NestedRecursorTableModel.extension C M H env old mode fuel decl raw q out result recs generated recursor). Qed.
Theorem growth:SourceModelExtension.Holds envC(em_cval middle)out(em_cval model).
Proof. exact(NestedRecursorTableModel.middle_extension C M H env old mode fuel decl raw q out result recs generated recursor recursor_growth). Qed.
Local Definition assigned:SourceAssignedRecursorReading.Holds envC(passShape q)recs value recEnv(em_cval recursor):=
  SourceConstructedActualRecursorModel.entries C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base.
Local Abbreviation point phi:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation carrier phi:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation fitted phi:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation injection phi:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Theorem checked:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds out(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->majorMember major=None->
  forall rule,In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  forall theta runmode runops dep us ctorUs args margs gamma rho actor anp anf,
  Env_find next(rr_ctor rule)=Some(CICtor actor anp anf)->
  length us=length(cv_lparams cv)->
  verifiedChecks runmode=true->
  IotaExecution.iotaCase3 next rule actor
    (fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams actor)args(InductiveBlocks.rulePrefixAt(passShape q)c)))=true->
  IotaExecution.fireCheck runmode runops next dep cv(InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)
    rule actor us ctorUs args margs=ret true->
  (forall a T,opInfer runops next dep a=ret T->SourceClaims.Full next nextModel theta dep a T)->
  (forall a b,opDefEq runops next dep a b=ret true->SourceClaims.DefEq next nextModel theta dep a b)->
  length gamma=dep->Sat(em_cval nextModel)next theta gamma rho->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)args->
  Forall(SourceIotaCertificates.Good next nextModel theta dep gamma rho)margs->
  length args=InductiveBlocks.majorIdxAt(passShape q)c+1->length margs=rr_ctorParams rule+rr_nfields rule->
  let phi:=Level_substFn theta(cv_lparams cv)us in
  let read:=fun a=>interp(em_cval nextModel)next theta rho(readAt dep a)in
  let xs:=map read(firstn(InductiveBlocks.rulePrefixAt(passShape q)c)args)in
  let is:=map read(skipn(InductiveBlocks.rulePrefixAt(passShape q)c)(firstn(InductiveBlocks.majorIdxAt(passShape q)c)args))in
  let fs:=skipn(rr_ctorParams rule)(map read margs)in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is->
  exists j,
    nth_error(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)j=Some rule /\
    fitted phi xs c(point phi c is)j fs /\
    WellDenoted(em_cval nextModel)next theta rho(readAt dep(mkAppN(EConst(rr_ctor rule)ctorUs)margs)) /\
    interp(em_cval nextModel)next theta rho(readAt dep(mkAppN(EConst(rr_ctor rule)ctorUs)margs))=injection phi c j fs.
Proof.
  intros next nextModel future c cv major rhss row outside rule member theta runmode runops dep us ctorUs args margs gamma rho actor anp anf
    actorFound arity verifiedRun case3 fire infer equal depth satisfied ready good argCount preparedCount phi read xs is fs prefixFit indexFit.
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ member)
    as(j&ctor&nf&rhs&ruleAt&majorCtor&rhsAt&name&fields&params&body&kind).
  rewrite outside in kind.
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  pose proof(SourceModelExtension.trans _ _ _ _ _ _ growth future)as extensionC.
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(which:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  pose(psi:=SourceCanonicalClasses.levels envC recs phi c).
  destruct(SourceConstructedConstructorEntry.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j ctor nf cb
    ltac:(rewrite selected;exact majorCtor))as[entry parameterCount].
  fold datum which in entry;rewrite selected in entry,parameterCount.
  pose proof(StoredConstructorReading.lookup C M H datum envC which j ctor _ nf entry)as storedLookup.
  pose proof(ContainerCtorLookup.found_name envC _ _ storedLookup)as named.
  change(cv_name ctor=StoredLfpDatum.constructorName datum which j)in named.
  assert(lookup:Env_find envC(cv_name ctor)=Some(CICtor ctor(majorNumParams major)nf))by(rewrite named;exact storedLookup).
  pose proof(SourceModelExtension.lookup _ _ _ _ extensionC _ _ lookup)as nextFound.
  rewrite <-name,actorFound in nextFound;injection nextFound as sameCtor sameNp sameNf;subst actor anp anf.
  assert(ctorArity:length ctorUs=length(cv_lparams ctor)).
  { pose proof(SourceConstructedConstructorUniverse.arity C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c j ctor nf cb
      ltac:(rewrite selected;exact majorCtor)prefixFit)as targetArity.
    rewrite selected in targetArity.
    pose proof(proj1(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ fire verifiedRun case3))as levels.
    unfold IotaExecution.recFireComparands in levels;rewrite kind in levels;cbn[auxRuleFire fst]in levels.
    pose proof(f_equal (@length nat)(UniverseCompare.isEquivList_sound _ _ levels(fun _=>0)))as lengths.
    rewrite !length_map,targetArity in lengths;exact lengths. }
  destruct(StoredRecursorLayout.accepted _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[prefixLayout[majorLayout ordered]].
  assert(enough:InductiveBlocks.rulePrefixAt(passShape q)c<=length args)by lia.
  destruct(SourceConstructedFirePins.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts next nextModel extensionC theta c cv major rhss rule us dep gamma rho base args
    (cv_lparams ctor)row outside member enough arity depth ready prefixFit)as[pinReady classFrame].
  set(ps:=map read(snd(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams ctor)args(InductiveBlocks.rulePrefixAt(passShape q)c)))).
  change(HoleMonotonicity.consList ps base=SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c)in classFrame.
  assert(psCount:length ps=majorNumParams major).
  { unfold ps,IotaExecution.recFireComparands;rewrite kind;cbn[auxRuleFire snd];rewrite !length_map;exact parameterCount. }
  assert(margsCount:length margs=majorNumParams major+nf)by(rewrite preparedCount,params,fields;reflexivity).
  pose(currentSigned:=SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta).
  destruct(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded];fold datum which in recorded,bounded.
  pose proof(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as clause;fold datum in clause.
  pose proof(SourceSignedContext.syntax C M H _ _ _ currentSigned datum recorded)as syntax.
  pose proof(SourceSignedContext.levels C M H _ _ _ currentSigned datum recorded)as levels.
  pose proof(SourceSignedContext.signatures C M H _ _ _ currentSigned datum recorded)as signature.
  pose proof(StoredConstructorReading.names C M H datum envC(SourceSignedContext.readings C M H _ _ _ currentSigned datum recorded))as names.
  pose proof(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit)as parameterSat.
  fold datum psi in parameterSat;rewrite <-classFrame in parameterSat.
  assert(jb:j<StoredLfpDatum.constructorCount datum which).
  { pose proof(proj2(SourceConstructedConstructorEntry.container C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c cb))as count.
    fold datum which in count;rewrite <-count,selected;apply nth_error_Some;rewrite majorCtor;discriminate. }
  assert(agrees:forall n,In n(cv_lparams ctor)->Level_substFn theta(cv_lparams ctor)ctorUs n=psi n).
  { exact(SourceConstructedFireUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts theta c cv major rhss j rule ctor nf us ctorUs next runmode runops dep args margs base xs
      row outside majorCtor ruleAt arity verifiedRun case3 fire prefixFit). }
  pose proof(proj1(SourceConstructedConstructorEntry.container C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c cb))as container.
  rewrite selected in container.
  destruct(ContainerConstructorResult.checked envC(NestedContextReindex.withFind ctx(Env_find envC))
    ltac:(intro n;reflexivity)_ _ _ container ctor nf(nth_error_In _ _ majorCtor))
    as[cp[rawFields[leaf[rawUs[actualLookup[strip head]]]]]].
  rewrite lookup in actualLookup;inversion actualLookup;subst cp.
  unfold GeneratedClassRecursorValue.indexFit in indexFit;fold datum which psi in indexFit;rewrite <-classFrame in indexFit.
  destruct(StoredComparedCaseThreeFit.checked C M H envC middle datum clause signature syntax levels names next nextModel extensionC
    theta runops dep gamma rho infer equal which j ctor(majorNumParams major)nf entry bounded jb
    rawFields leaf _ rawUs strip head runmode cv(InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)
    rule us ctorUs args margs psi base verifiedRun params case3 fire ctorArity agrees depth satisfied ready good pinReady
    ltac:(rewrite argCount;lia)margsCount psCount parameterSat indexFit)as[fittedPayload[denoted constructorValue]].
  assert(pointValue:point phi c is=TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum which psi)is)by(reflexivity).
  exists j;split;[exact ruleAt|split].
  - change(StoredLfpDatum.Fits C M H datum psi
      (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c)
      (StoredLfpDatum.carrier C M H datum psi(SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c))
      (point phi c is)which j fs).
    rewrite <-classFrame,pointValue;unfold fs;rewrite params;exact fittedPayload.
  - split;[rewrite name;exact denoted|].
    change(interp(em_cval nextModel)next theta rho(readAt dep(mkAppN(EConst(rr_ctor rule)ctorUs)margs))=
      StoredLfpDatum.injection datum psi which j fs).
    rewrite name;unfold fs;rewrite params;exact constructorValue.
Qed.
End Constructed.
End NestedAuxCaseThreeFit.
Print Assumptions NestedAuxCaseThreeFit.checked.
