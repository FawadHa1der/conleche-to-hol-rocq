(** Actual full case-three certificates construct the selected canonical
    payload and its exact future constructor reading, without a nonpoint major. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module NestedOwnCaseThreeFit.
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
  forall c cv major rhss m,nth_error recs c=Some(cv,(major,rhss))->majorMember major=Some m->
  forall rule,In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  forall theta runmode runops dep us ctorUs args margs gamma rho actor anp anf,
  Env_find next(rr_ctor rule)=Some(CICtor actor anp anf)->
  length us=length(cv_lparams cv)->length ctorUs=length(cv_lparams actor)->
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
  intros next nextModel future c cv major rhss m row ownMajor rule member theta runmode runops dep us ctorUs args margs gamma rho actor anp anf
    actorFound arity ctorArity verifiedRun case3 fire infer equal depth satisfied ready good argCount preparedCount phi read xs is fs prefixFit indexFit.
  destruct(NestedOwnRuleOrigins.source_rule C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts c cv major rhss m row ownMajor rule member)
    as(mb&j&ctor&nf&rhs&cs&ctorRow&ctorAt&majorCtor&ruleAt&rhsAt&lookup&name&fields&params&body&plain).
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  pose proof(SourceModelExtension.trans _ _ _ _ _ _ growth future)as extensionC.
  pose proof(SourceModelExtension.lookup _ _ _ _ extensionC _ _ lookup)as nextFound.
  rewrite <-name,actorFound in nextFound;injection nextFound as sameCtor sameNp sameNf;subst actor anp anf.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as contextRun.
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun))))as np.
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceReturnedClassCoverage.class_run _ _ _ _ _(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))
    facts c m cb ltac:(rewrite selected;exact ownMajor))as[memberBound[target metadata]].
  rewrite selected in metadata;destruct(metadata m ownMajor)as[indName[levelNames[majorArgs[majorParams restMetadata]]]].
  assert(paramNumber:majorNumParams major=ctxNumParams ctx)by(rewrite majorParams,np;reflexivity).
  destruct(StoredRecursorLayout.accepted _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[prefixLayout[majorLayout ordered]].
  assert(prefixBound:ctxNumParams ctx<=InductiveBlocks.rulePrefixAt(passShape q)c).
  { rewrite prefixLayout,(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),np;lia. }
  set(ps:=firstn(ctxNumParams ctx)(map read args)).
  assert(parameterValues:ps=firstn(InductiveBlocks.bs_nP(passShape q))xs).
  { unfold ps,xs;rewrite np,!firstn_map,firstn_firstn,Nat.min_l by(rewrite <-np;exact prefixBound);reflexivity. }
  assert(psCount:length ps=ctxNumParams ctx).
  { unfold ps;rewrite length_firstn,length_map,argCount;apply Nat.min_l;lia. }
  assert(margsCount:length margs=ctxNumParams ctx+nf)by(rewrite preparedCount,params,fields;reflexivity).
  assert(fsCount:length fs=nf)by(unfold fs;rewrite params,length_skipn,length_map,margsCount;lia).
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(which:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  assert(datumOwn:datum=own)by(unfold datum,SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite selected,ownMajor;reflexivity).
  assert(classLevels:SourceCanonicalClasses.levels envC recs phi c=phi)
    by(unfold SourceCanonicalClasses.levels,SourceTargetClasses.levels;rewrite selected,ownMajor;reflexivity).
  assert(classFrame:SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c=HoleMonotonicity.consList ps base).
  { unfold SourceCanonicalClasses.frame,SourceTargetClasses.frame;rewrite selected,ownMajor,parameterValues;reflexivity. }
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
  fold datum in parameterSat;rewrite classLevels,classFrame in parameterSat.
  destruct(SourceConstructedConstructorEntry.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c j ctor nf cb
    ltac:(rewrite selected;exact majorCtor))as[entry unused].
  fold datum which in entry;rewrite selected,paramNumber in entry.
  assert(jb:j<StoredLfpDatum.constructorCount datum which).
  { unfold datum,which;rewrite <-(proj2(SourceConstructedConstructorEntry.container C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit c cb)),selected.
    apply nth_error_Some;rewrite majorCtor;discriminate. }
  assert(ctorLevels:cv_lparams ctor=ctxLps ctx).
  { apply(NestedFinalReadings.levels C M H env old mode fuel sourceNp decl raw q out result shape ctor nf).
    apply in_concat;exists cs;split;[exact(nth_error_In _ _ ctorRow)|exact(nth_error_In _ _ ctorAt)]. }
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[recLevels ruleScope].
  assert(includes:forall n,In n(cv_lparams ctor)->In n(cv_lparams cv)).
  { intros n inside;rewrite ctorLevels,(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)))in inside.
    rewrite recLevels;unfold GeneratedRecursorLevels.params;destruct(InductiveBlocks.bs_large(passShape q));[right;exact inside|exact inside]. }
  destruct(StoredPlainFirePayload.checked C M H envC middle datum clause signature syntax levels names next nextModel extensionC
    theta runops dep gamma rho infer equal which j ctor(ctxNumParams ctx)nf entry runmode cv
    (InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)rule us ctorUs args margs base
    verifiedRun plain params case3 fire ctorArity arity includes depth satisfied ready good margsCount
    ltac:(rewrite argCount;lia)parameterSat)as[values[payload[denoted[preparedReady[residual[rest[residualRun[tele[residualGood[residualDenoted[residualType residualMember]]]]]]]]]]].
  change(map read margs=ps++skipn(ctxNumParams ctx)(map read margs))in values.
  assert(valueArgs:map read margs=ps++fs)by(unfold fs;rewrite params;exact values).
  assert(fieldPayload:HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)phi
    (StoredLfpDatum.frame C M H datum phi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum phi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum phi which j)fs).
  { unfold fs;rewrite params;exact payload. }
  assert(agrees:forall n,In n(cv_lparams ctor)->Level_substFn theta(cv_lparams ctor)ctorUs n=phi n).
  { exact(PlainFireUniverse.plain runmode runops next dep cv(InductiveBlocks.majorIdxAt(passShape q)c)
      (InductiveBlocks.rulePrefixAt(passShape q)c)rule ctor us ctorUs args margs verifiedRun plain case3 fire arity includes theta). }
  pose proof(NestedFinalReadings.ctor_runs C M H env old mode fuel decl raw q out result m cs ctorRow)as sumRun.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ sumRun)j ctor nf ctorAt)
    as[sorts[sortAt ctorCheck]].
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctorCheck)
    as[returned[checked[rawFields[leaf[pfvs[ptail[tfvs[ttail[fvs[rest0[strip[leafHead more]]]]]]]]]]]].
  assert(scoped:forall a,In a margs->FlatPositivityMono.Scoped dep a).
  { intros a inside;exact(SourceFramedReading.scope _ _(proj1(proj1(Forall_forall _ _)good a inside))). }
  pose proof(StoredRuntimeResultIndices.reading C M H envC middle datum clause signature syntax levels names next nextModel extensionC
    which j ctor(ctxNumParams ctx)nf entry rawFields leaf _ _ strip leafHead phi base ps psCount parameterSat
    theta ctorUs margs residual dep rho fs rest ctorArity margsCount fsCount agrees scoped residualRun valueArgs
    ltac:(rewrite <-valueArgs;exact tele))as retained.
  unfold GeneratedClassRecursorValue.indexFit in indexFit;fold datum which in indexFit;rewrite classLevels,classFrame in indexFit.
  assert(width:which<StoredLfpDatum.width datum)
    by(exact(Nat.lt_le_trans _ _ _ bounded(StoredLfpDatum.members_first C M H datum(em_cval middle)clause))).
  pose proof(StoredCaseThreeIndex.checked C M H datum(em_cval middle)clause next nextModel theta runops dep gamma rho equal
    phi(HoleMonotonicity.consList ps base)which j fs parameterSat width jb fieldPayload
    runmode cv(InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)rule ctor us ctorUs args margs residual(ctxNumParams ctx)
    verifiedRun params ltac:(rewrite argCount;lia)case3 fire residualRun satisfied(conj residualGood residualDenoted)ready retained indexFit)as indexValues.
  pose proof(StoredIndexVectorFit.checked C M H datum(em_cval middle)clause phi(HoleMonotonicity.consList ps base)parameterSat
    which j fs is width jb fieldPayload indexFit indexValues)as fittedPayload.
  pose proof(StoredRuntimeConstructorApplication.checked C M H envC middle datum clause signature syntax levels names next nextModel extensionC
    which j ctor(ctxNumParams ctx)nf entry bounded jb phi base ps fs psCount parameterSat fieldPayload
    theta ctorUs rho dep margs agrees valueArgs)as constructorValue.
  assert(pointValue:point phi c is=TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum which phi)is).
  { unfold SourceClassPoint.point;fold datum which;rewrite classLevels;reflexivity. }
  exists j;split;[exact ruleAt|split].
  - change(StoredLfpDatum.Fits C M H datum(SourceCanonicalClasses.levels envC recs phi c)
      (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c)
      (StoredLfpDatum.carrier C M H datum(SourceCanonicalClasses.levels envC recs phi c)
        (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c))
      (point phi c is)which j fs).
    rewrite classLevels,classFrame,pointValue;exact fittedPayload.
  - split;[rewrite name;exact denoted|].
    change(interp(em_cval nextModel)next theta rho(readAt dep(mkAppN(EConst(rr_ctor rule)ctorUs)margs))=
      StoredLfpDatum.injection datum(SourceCanonicalClasses.levels envC recs phi c)which j fs).
    rewrite classLevels,name;exact constructorValue.
Qed.
End Constructed.
End NestedOwnCaseThreeFit.
Print Assumptions NestedOwnCaseThreeFit.checked.
