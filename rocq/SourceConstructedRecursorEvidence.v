(** Every returned own or auxiliary recursor receives persistent runtime
    evidence in the exact constructed final model, with all companions derived. *)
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
From ConLeche Require Import NestedOwnMajorPreparation NestedOwnKStep NestedOwnCaseThreeStep
  NestedOwnPositiveStep NestedOwnRuleUniverse SourceRecursorEvidence IotaRunFacts MajorPreparation CoreReduction.
From ConLeche Require Import NestedOwnRecursorEvidence NestedAuxCaseThreeStep NestedAuxPositiveStep
  SourceConstructedKStep SourceConstructedRuntimeCompanions SourceConstructedCapabilities
  SourceExtendedEtaPreparation SourceEtaBuilder StoredCapabilitySyntax StoredConstructorRuntime.
From ConLeche Require Import SourceRecursorOrigins SourceConstructedActualModel SourceInstalledInvariant NestedConstructedFields.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRecursorEvidence.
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
Hypothesis prior_capabilities:StoredCapabilitySyntax.Coverage env
  (SourceStoredFoundation.blocks C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Lemma capabilities:StoredCapabilitySyntax.Coverage envC allBlocks.
Proof.
  exact(SourceConstructedCapabilities.middle C M H env old mode fuel sourceNp decl raw q out result
    shape prior prior_capabilities verified OccChoice TupleExt TreeMeta).
Qed.
Lemma runtime:StoredConstructorRuntime.Coverage C M H out(em_cval model)allBlocks.
Proof.
  exact(SourceConstructedRuntimeCompanions.all_blocks C M H env old mode fuel sourceNp decl raw q out result
    model growth shape prior verified OccChoice TupleExt TreeMeta).
Qed.
Lemma eta:SourceEtaBuilder.Holds out(em_cval model).
Proof.
  exact(SourceConstructedRuntimeCompanions.eta C M H env old mode fuel sourceNp decl raw q out result
    model growth shape prior verified OccChoice TupleExt TreeMeta).
Qed.
Theorem entry:forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->
  SourceRecursorEvidence.At out(em_cval model)(cv_name cv)cv
    (InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)
    (tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss).
Proof.
  intros c cv major rhss row;destruct(majorMember major)as[m|]eqn:which.
  - exact(NestedOwnRecursorEvidence.entry C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated c cv major rhss m row which).
  - intros next nextModel future lookup theta limit runmode verifiedRun lower dep e us reduct head run.
    destruct(IotaRunFacts.iota_success runmode(MajorPreparation.fullOps(CoreReduction.majorCalls(CoreKnot.pureKnot runmode limit)))
      (MajorPreparation.prepareMajor runmode(CoreReduction.majorCalls(CoreKnot.pureKnot runmode limit)))next dep e reduct run)
      as(name&us'&rcv&mi&rp&rules&prepared&actualHead&actualLookup&count&arity&typed&prepare&preparedRun).
    rewrite head in actualHead;inversion actualHead;subst name us'.
    rewrite lookup in actualLookup;inversion actualLookup;subst rcv mi rp rules.
    assert(red:SourceClaims.Red next nextModel theta dep
      (nth(InductiveBlocks.majorIdxAt(passShape q)c)(getAppArgs e)(EBVar 0))prepared).
    { eapply SourceExtendedEtaPreparation.prepared with(find:=Env_find envC)(source:=out)(sourceval:=em_cval model)
        (cv:=cv)(rp:=InductiveBlocks.rulePrefixAt(passShape q)c)(major:=major)(rhss:=rhss)
        (coreMode:=runmode)(limit:=limit).
      all:try eassumption.
      - intros n ci found;exact(SourceModelExtension.lookup _ _ _ _ growth n ci found).
      - exact eta.
      - intros f d a T hf hr;exact(SourceKnot.io_sound next nextModel theta _(lower f runmode hf verifiedRun)d a T hr).
      - intros f d a b hf hr;exact(SourceKnot.whnf_sound next nextModel theta _(lower f runmode hf verifiedRun)d a b hr).
      - reflexivity. }
    destruct(IotaRunFacts.prepared_success _ _ _ _ _ _ _ _ _ _ _ _ preparedRun)
      as(ctorName&ctorUs&ctor&np&nf&rule&ctorHead&ctorFound&selected&preparedCount&fire&output).
    destruct(IotaRunFacts.selected_rule_stored _ _ _ selected)as[member nameEq].
    subst reduct;rewrite <-nameEq in ctorHead,ctorFound.
    destruct(rr_k rule)eqn:isK.
    + eapply SourceConstructedKStep.reduction with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(g:=g)(pre:=pre)(gens:=gens)(base:=base)
        (c:=c)(cv:=cv)(major:=major)(rhss:=rhss);try eassumption;exact capabilities.
    + destruct(IotaExecution.iotaCase3 next rule ctor
        (fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams ctor)(getAppArgs e)(InductiveBlocks.rulePrefixAt(passShape q)c))))eqn:case3.
      * eapply NestedAuxCaseThreeStep.reduction with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(g:=g)(pre:=pre)(gens:=gens)(base:=base)
          (c:=c)(cv:=cv)(major:=major)(rhss:=rhss)(actor:=ctor)(anp:=np)(anf:=nf)
          (runmode:=runmode)(runops:=MajorPreparation.fullOps(CoreReduction.majorCalls(CoreKnot.pureKnot runmode limit))).
        all:try eassumption.
        -- intros a T ht;exact(SourceKnot.infer_sound next nextModel theta _(lower limit runmode ltac:(lia)verifiedRun)dep a T ht).
        -- intros a b ht;exact(SourceKnot.defeq_sound next nextModel theta _(lower limit runmode ltac:(lia)verifiedRun)dep a b ht).
      * eapply NestedAuxPositiveStep.reduction with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(g:=g)(pre:=pre)(gens:=gens)(base:=base)
          (c:=c)(cv:=cv)(major:=major)(rhss:=rhss)(actor:=ctor)(anp:=np)(anf:=nf);try eassumption.
        -- exact runtime.
        -- exact capabilities.
Qed.
Theorem installed:SourceRecursorEvidence.Holds out(em_cval model).
Proof.
  intros name cv mi rp rules found.
  destruct(SourceRecursorOrigins.tail _ _ _ _ _ _
    (NestedPassFacts.formers _ _ _ _ _ _ _ source)
    (NestedConstructorConstruction.tail C M H env old mode fuel decl raw q out result)
    name cv mi rp rules found)as[oldFound|newName].
  - exact(SourceRecursorEvidence.at_extension env(em_cval old)out(em_cval model)
      (NestedConstructedFields.old_extension C M H env old mode fuel decl raw q out result model growth)
      name cv mi rp rules(SourceInstalledInvariant.recursors C M H env old
        (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old
          (SourceSignedFoundation.stored C M H env old prior)))name cv mi rp rules oldFound)).
  - rewrite <-(SourceRecursorOrigins.generated_names _ _ _ _ _ _ _ _ _ _ _ generated)in newName.
    rewrite map_map in newName;apply in_map_iff in newName as[[rcv[major rhss]][named inside]].
    apply In_nth_error in inside as[c row].
    pose proof(proj1(SourceConstructedActualModel.entries C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta recs g pre gens facts base generated c(rcv,(major,rhss))row))as assignedEntry.
    cbn[fst snd]in named,assignedEntry;rewrite named,found in assignedEntry.
    inversion assignedEntry;subst cv mi rp rules;rewrite <-named;exact(entry c rcv major rhss row).
Qed.
End Constructed.
End SourceConstructedRecursorEvidence.
Print Assumptions SourceConstructedRecursorEvidence.entry.
Print Assumptions SourceConstructedRecursorEvidence.installed.
