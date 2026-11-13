(** The actual own-rule no-certificate branch has positive payload sort
    at the recursor instance, from its installed metadata and source tests. *)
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
From ConLeche Require Import PlainNeverPropUniverse NestedStoredMetadata NestedFinalReadings ConstructorGroupFacts
  CheckedRuleK StoredRuleScopes GeneratedRecursorLevels IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOwnRuleUniverse.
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
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort(passShape q).
Proof.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as run.
  unfold blockNestCtx in run;apply bind_ok in run as[cv[firstRun run]];
    apply bind_ok in run as[[ps tail][openRun run]];apply bind_ok in run as[hs[holesRun run]];inversion run;reflexivity.
Qed.
Theorem positive:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds out(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss m,nth_error recs c=Some(cv,(major,rhss))->majorMember major=Some m->
  forall theta rule actor anp anf us args rp,
  In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  Env_find next(rr_ctor rule)=Some(CICtor actor anp anf)->length us=length(cv_lparams cv)->rr_k rule=false->
  IotaExecution.iotaCase3 next rule actor
    (fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams actor)args rp))=false->
  Level_eval(Level_substFn theta(cv_lparams cv)us)(InductiveBlocks.bs_resSort(passShape q))<>0.
Proof.
  intros next nextModel future c cv major rhss m row ownMajor theta rule actor anp anf us args rp member actorFound arity notK notCase.
  destruct(NestedOwnRuleOrigins.source_rule C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts c cv major rhss m row ownMajor rule member)
    as(mb&j&ctor&nf&rhs&cs&ctorRow&ctorAt&majorCtor&ruleAt&rhsAt&lookup&name&fields&params&body&plain).
  pose proof(SourceModelExtension.trans _ _ _ _ _ _ growth future)as extensionC.
  pose proof(SourceModelExtension.lookup _ _ _ _ extensionC _ _ lookup)as nextFound.
  rewrite <-name,actorFound in nextFound;injection nextFound as sameCtor sameNp sameNf;subst actor anp anf.
  pose proof(NestedStoredMetadata.member_lookup C M H env old mode fuel decl raw q out result m mb)as formerFound.
  change(Env_find envC(nth m(ctxNames ctx)NAnon)=Some(CIInd(nth m(passFormers q)InductiveBlocks.defaultCV)
    (InductiveBlocks.blockCapsAt(passShape q)m(InductiveBlocks.blockRawRec raw))))in formerFound.
  pose proof(SourceModelExtension.lookup _ _ _ _ extensionC _ _ formerFound)as nextFormer.
  pose proof(NestedStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q out result shape m mb)as formerLevels.
  pose proof(NestedFinalReadings.ctor_runs C M H env old mode fuel decl raw q out result m cs ctorRow)as sumRun.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ sumRun)j ctor nf ctorAt)
    as[sorts[sortAt ctorCheck]].
  assert(ctorLevels:cv_lparams ctor=ctxLps ctx).
  { apply(NestedFinalReadings.levels C M H env old mode fuel sourceNp decl raw q out result shape ctor nf).
    apply in_concat;exists cs;split;[exact(nth_error_In _ _ ctorRow)|exact(nth_error_In _ _ ctorAt)]. }
  destruct(StoredRuleScopes.entry _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[recLevels ruleScope].
  assert(includes:forall n,In n(cv_lparams(nth m(passFormers q)InductiveBlocks.defaultCV))->In n(cv_lparams cv)).
  { intros n inside;rewrite formerLevels in inside.
    rewrite(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ (NestedPassFacts.context _ _ _ _ _ _ _ source))))in inside.
    rewrite recLevels;unfold GeneratedRecursorLevels.params;destruct(InductiveBlocks.bs_large(passShape q));[right;exact inside|exact inside]. }
  assert(sortDeclared:Level_allParamsDefined(cv_lparams(nth m(passFormers q)InductiveBlocks.defaultCV))(ctxSort ctx)=true).
  { rewrite formerLevels;exact(NestedFinalReadings.sort_declared C M H env old mode fuel sourceNp decl raw q out result shape). }
  assert(capSort:caps_sortZ(InductiveBlocks.blockCapsAt(passShape q)m(InductiveBlocks.blockRawRec raw))=InductiveBlocks.zeronessOf(ctxSort ctx)).
  { rewrite context_sort;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members(passShape q))InductiveBlocks.defaultMember))as[|a[|b rest]];reflexivity. }
  rewrite <-context_sort.
  exact(PlainNeverPropUniverse.positive next rule ctor(nth m(ctxNames ctx)NAnon)(map LParam(ctxLps ctx))
    (nth m(passFormers q)InductiveBlocks.defaultCV)(InductiveBlocks.blockCapsAt(passShape q)m(InductiveBlocks.blockRawRec raw))
    (ctxSort ctx)cv us args rp theta(CheckedRuleK.constructor_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ctorCheck)
    nextFormer capSort ltac:(rewrite ctorLevels,formerLevels;reflexivity)sortDeclared arity includes plain notK notCase).
Qed.
End Constructed.
End NestedOwnRuleUniverse.
Print Assumptions NestedOwnRuleUniverse.positive.
