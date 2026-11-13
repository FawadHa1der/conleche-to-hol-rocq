(** Every actual returned constructor position has the constructed canonical stored constructor-reading entry in the current model. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedConstructorEntry.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V).
Hypothesis fit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Theorem container:forall c,c<length recs->
  nestContainer next(majorInd(SourceTargetClasses.major recs c))=
    Some(majorNumParams(SourceTargetClasses.major recs c),majorCtors(SourceTargetClasses.major recs c)) /\
  length(majorCtors(SourceTargetClasses.major recs c))=
    StoredLfpDatum.constructorCount(SourceCanonicalClasses.datum own allBlocks envC recs c)
      (SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
Proof.
  intros c cb.
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(member:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  pose proof(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  fold datum member in recorded,bounded.
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[target[former[caps[targetAt[majorAt[found[name[arity[params[indices[formerType levels]]]]]]]]]]].
  fold datum member in found,name,params,indices.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  assert(container:nestContainer next(majorInd(SourceTargetClasses.major recs c))=
    Some(majorNumParams(SourceTargetClasses.major recs c),majorCtors(SourceTargetClasses.major recs c))).
  { destruct(majorMember(SourceTargetClasses.major recs c))as[k|]eqn:ownMajor.
    - destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c k cb ownMajor)
        as[bound[which metadata]].
      destruct(metadata k ownMajor)as[named[univs[arguments[np[indexCount[ctors openers]]]]]].
      assert(datumEq:datum=own)by(unfold datum,SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite ownMajor;reflexivity).
      assert(memberEq:member=k)by(unfold member,SourceCanonicalClasses.member,SourceTargetClasses.member;rewrite ownMajor;exact which).
      rewrite datumEq,memberEq in bounded,name.
      rewrite <-name,np,ctors.
      rewrite <-(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)))).
      rewrite(nth_error_nth _ _ [] (NestedStoredMetadata.row C M H env old mode fuel decl raw q out result k bounded)).
      exact(NestedStoredMetadata.container C M H env old mode fuel decl raw q out result next ltac:(intro n;reflexivity)k bounded).
    - destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
        as[other[otherBound[otherAt[row[inClasses rest]]]]].
      destruct(SourceOutsideClassMetadata.pass _ _ _ _ _ passed _ _ context _ _ _
        (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)_ inClasses ownMajor)
        as[external[nonquot[count container]]].
      assert(outside:Name_mem(majorInd(SourceTargetClasses.major recs c))(ctxNames ctx)=false).
      { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context));exact external. }
      rewrite(proj1(proj2(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))
        (majorInd(SourceTargetClasses.major recs c))outside)in container;exact container. }
  pose proof(StoredContainerCoverage.block_metadata envC next allBlocks
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)datum recorded)as metadata.
  destruct(StoredContainerCoverage.constructors envC next datum metadata member bounded)
    as[np[entries[reached[count ordered]]]].
  rewrite name,container in reached;inversion reached;subst np entries.
  exact(conj container count).
Qed.
Theorem checked:forall c j cv nf,c<length recs->
  nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)->
  let datum:=SourceCanonicalClasses.datum own allBlocks envC recs c in
  let member:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c in
  StoredConstructorReading.Entry C M H datum envC member j cv(majorNumParams(SourceTargetClasses.major recs c))nf /\
  length(majorArgs(SourceTargetClasses.major recs c))=majorNumParams(SourceTargetClasses.major recs c).
Proof.
  intros c j cv nf cb selected datum member.
  pose proof(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  fold datum member in recorded,bounded.
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[target[former[caps[targetAt[majorAt[found[name[arity[params[indices[formerType levels]]]]]]]]]]].
  fold datum member in found,name,params,indices.
  destruct(container c cb)as[container count];fold datum member in count.
  pose proof(StoredContainerCoverage.block_metadata envC next allBlocks
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)datum recorded)as metadata.
  destruct(StoredContainerCoverage.constructors envC next datum metadata member bounded)
    as[np[entries[reached[count' ordered]]]].
  rewrite name,container in reached;inversion reached;subst np entries.
  assert(jbound:j<StoredLfpDatum.constructorCount datum member).
  { rewrite <-count;apply nth_error_Some;rewrite selected;discriminate. }
  destruct(StoredConstructorReading.constructors C M H datum envC
    (SourceSignedContext.readings C M H _ _ _ currentSigned datum recorded)member bounded j jbound)
    as[other[np[nf' entry]]].
  pose proof(StoredConstructorReading.lookup C M H datum envC member j other np nf' entry)as lookup.
  rewrite(ordered j cv nf selected)in lookup;inversion lookup;subst other np nf'.
  split;[exact entry|].
  destruct(StoredConstructorReading.canonical C M H datum envC member j cv _ nf entry)
    as[crest[canon[free readings]]].
  rewrite(params phi),(proj1(readings phi));reflexivity.
Qed.
Theorem selected:forall c j,c<length recs->
  j<StoredLfpDatum.constructorCount(SourceCanonicalClasses.datum own allBlocks envC recs c)
      (SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c)->
  exists cv nf,nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf).
Proof.
  intros c j cb jb;rewrite <-(proj2(container c cb))in jb.
  destruct(nth_error(majorCtors(SourceTargetClasses.major recs c))j)as[[cv nf]|]eqn:found;
    [exists cv,nf;reflexivity|apply nth_error_None in found;lia].
Qed.
End Constructed.
End SourceConstructedConstructorEntry.
Print Assumptions SourceConstructedConstructorEntry.checked.
