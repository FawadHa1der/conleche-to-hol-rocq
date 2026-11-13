(** The actual selected minor accepts the retained raw fields and every
    actual graph IH, yielding its exact generated source conclusion. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMinorApplication.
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
Theorem checked:forall c t j fs,c<length recs->P.mem C t(indices c)->fitted c t j fs->forall F,
  P.mem C F(P.piSet C M(NestedNodeCalls.classPredecessors C M(length recs)indices carrier calls(c,(j,fs)))bound)->
  let target:=GeneratedCallData.classOf(passReading q)c in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  exists fvs res,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res) /\
  P.mem C(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base xs(c,(j,fs))F)
    (interp(em_cval middle)envC phi(HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))
      (readAt(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g target x fvs res))).
Proof.
  intros c t j fs cb index fittedCaller F recursive target x.
  pose proof fittedCaller as payload;unfold SourceCanonicalClasses.fitted,StoredClassFamily.fitted in payload.
  destruct(SourceConstructedConstructorEntry.selected C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cb(proj1 payload))
    as[cv[nf selected]].
  destruct(SourceConstructedMinorScopes.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[ty[fvs[res[ws[ihs[minorRun[opened[restored[ihRun[scoped[conclusion[minorMember[declared[walkScope rowScopes]]]]]]]]]]]]]].
  fold target x in minorRun,opened,restored,ihRun,scoped,conclusion,minorMember,declared,walkScope,rowScopes.
  pose proof(SourceConstructedRawFieldFit.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c t j fs cb fittedCaller
    fvs res opened)as rawFit.
  destruct(SourceConstructedMinorSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[pos[meta[ty'[slot[minorRun'[tyScope[minorMember'[declared'[walked'[args[ownMotive[rowMotives rest]]]]]]]]]]]].
  fold target x in rowMotives.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c j cv nf cb selected)
    as[targetBound[majorAt[ctorAt[ctorRun[ctorValue[ctorCount[rhs[rhsAt ruleRun]]]]]]]].
  fold target x in ruleRun.
  destruct(GeneratedCallRun.rows _ _ _ _ _ _ ruleRun)as[fvs'[res'[ws'[opened'[restored' rows]]]]].
  rewrite opened in opened';inversion opened';subst fvs' res'.
  rewrite restored in restored';inversion restored';subst ws'.
  pose proof(proj1(GeneratedCallCallees.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts))as gensCount.
  assert(prefixCount:length xs=length(genPrefix g)).
  { rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit)as count.
    rewrite ConstructorFieldInvariants.readFields_length in count;exact count. }
  assert(fieldCount:length fs=ctorNumFields x).
  { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ rawFit)as count.
    rewrite ConstructorFieldInvariants.readFields_length,length_map,(proj1(openPisAtFvars_vars _ _ _ _ _ opened))in count;exact count. }
  assert(data:GeneratedCallData.data g(passReading q)c j=map(GeneratedCallData.row g(passReading q)x fvs ws)(GeneratedSlotList.rows x)).
  { unfold GeneratedCallData.data;fold x;rewrite opened,restored;reflexivity. }
  set(values:=GeneratedClassMinor.hypotheses C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base xs c j fs F).
  assert(valuesEq:values=map(fun r=>GeneratedClassMinor.hypothesis C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base
    (GeneratedCallData.row g(passReading q)x fvs ws r)xs fs F)(GeneratedSlotList.rows x)).
  { unfold values,GeneratedClassMinor.hypotheses;rewrite data,map_map;reflexivity. }
  exists fvs,res;split;[exact opened|].
  change(P.mem C(SpineModel.apps(GeneratedClassMinor.minorValue C M g(passReading q)xs c j)(fs++values))
    (interp(em_cval middle)envC phi(HoleMonotonicity.consList fs(HoleMonotonicity.consList xs base))
      (readAt(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g target x fvs res)))).
  eapply(GeneratedMinorApplication.applied C M H(em_cval middle)envC phi g(passReading q)target x ty fvs res ws ihs
    minorRun opened restored ihRun scoped conclusion rowScopes(HoleMonotonicity.consList xs base)
    (GeneratedClassMinor.minorValue C M g(passReading q)xs c j)fs values minorMember rawFit).
  - rewrite valuesEq,length_map;reflexivity.
  - intros l i target' tele v rowAt valueAt.
    rewrite valuesEq,nth_error_map,rowAt in valueAt;inversion valueAt;subst v.
    pose proof(nth_error_In _ _ rowAt)as inRows.
    destruct(rows i target' tele inRows)as[vs[indices'[name[parts called]]]].
    destruct(GeneratedSlotList.rows_member _ _ _ _ inRows)as[ib kind].
    destruct(rowMotives i target' tele kind)as[mpos[motive motiveBound]].
    pose proof(GeneratedRowMotive.checked C M H(em_cval middle)envC phi g(passReading q)gens x fvs ws i target' tele name mpos
      gensCount called motive xs fs base prefixCount fieldCount ltac:(lia))as motiveEq.
    unfold ST in motiveEq;rewrite motiveEq.
    rewrite FlatFieldTelescope.consList_append.
    exact(SourceConstructedHypothesisDomain.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c t j fs
      (GeneratedCallData.row g(passReading q)x fvs ws(i,(target',tele)))cb index fittedCaller
      ltac:(rewrite data;apply in_map;exact inRows)F recursive).
Qed.
End Constructed.
End SourceConstructedMinorApplication.
Print Assumptions SourceConstructedMinorApplication.checked.
