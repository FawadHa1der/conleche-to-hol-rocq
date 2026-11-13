(** The motive at its actual generated prefix slot has the required range
    on every fitted canonical index and carrier element. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMotiveRange.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V)(c:nat).
Hypothesis cb:c<length recs.
Hypothesis fit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Local Abbreviation datum:=(SourceCanonicalClasses.datum own allBlocks envC recs c).
Local Abbreviation member:=(SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
Local Abbreviation theta:=(SourceCanonicalClasses.levels envC recs phi c).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
Local Abbreviation ids:=(StoredLfpDatum.indexFields datum member theta).
Theorem checked:forall is major,
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)theta frame ids is->
  P.mem C major(P.app C M(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c)
    (SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi c is))->
  P.mem C(SpineModel.apps(GeneratedClassMinor.motiveValue C M g(passReading q)xs c)(is++[major]))(typeU(Level_eval phi(genElim g))).
Proof.
  intros is major fitted memberValue.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
    as[target[targetBound[targetAt[majorAt[inClasses targetMember]]]]].
  pose proof(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes)as[classCount[_ targetBounds]].
  pose proof(proj1(Forall_forall _ _)targetBounds target(nth_error_In _ _ targetAt))as targetBound'.
  destruct(MotiveSlotFacts.motiveSlot_exists(passReading q)target ltac:(rewrite <-classCount;exact targetBound'))as[s slot].
  assert(slot':motiveSlot(mkClassRead(genSlots g)[])target=Some s).
  { rewrite(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact slot. }
  assert(count:length(genParams g)=genNumParams g).
  { rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
      (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
    rewrite(SourcePassContextParameters.checked _ _ _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)context).
    destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[_[_[np[len rest]]]];rewrite len,np;reflexivity. }
  pose proof(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as prefix.
  destruct(MotiveSlotFacts.prefix_motive g pre target s prefix count slot')as[ty[slotAt motiveTy]].
  assert(depthBound:genNumParams g+s<length pre)by(apply nth_error_Some;rewrite slotAt;discriminate).
  assert(size:length xs=length pre).
  { rewrite(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit),ConstructorFieldInvariants.readFields_length;reflexivity. }
  assert(lower:InductiveBlocks.bs_nP(passShape q)<=genNumParams g+s).
  { rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);lia. }
  pose proof(proj1(SourceConstructedGeneratedFrame.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target(genNumParams g+s)
    cb fit targetAt lower ltac:(lia)))as argsScoped.
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[other[cv[caps[otherAt[majorAt'[found[name[arity[params[indexCount[former equal]]]]]]]]]]].
  rewrite targetAt in otherAt;inversion otherAt;subst other.
  pose proof(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  set(signedCurrent:=SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta).
  pose proof(SourceSignedContext.syntax C M H _ _ _ signedCurrent datum recorded)as syntax.
  destruct(StoredFormerSyntax.telescope envC(em_cval middle)datum syntax member bounded)
    as[rawCv[rawCaps[lookup[closed[noFree rest]]]]].
  rewrite found in lookup;inversion lookup;subst rawCv rawCaps.
  assert(formerScoped:Scoped 0(nth target(genFormerTys g)defaultExpr)).
  { rewrite former;split.
    - rewrite NestedFrameCrest.levels_range.
      pose proof(FlatConstructorInstallation.hasFvar_range _ noFree);lia.
    - rewrite CachedStoredFrames.levels_bound.
      pose proof(FlatConstructorInstallation.bvarBound_guard _ _ closed);lia. }
  assert(tailScoped:forall tail,instPisWith(majorArgs(nth target(genClasses g)defaultMajor))(nth target(genFormerTys g)defaultExpr)=Some tail->
    Scoped(genNumParams g+s)tail).
  { intros tail specialized;apply(ConstructorCrestReading.instPisWith_scoped _ (nth target(genFormerTys g)defaultExpr) tail _ argsScoped);[destruct formerScoped;lia|exact(proj2 formerScoped)|exact specialized]. }
  destruct(GeneratedPrefixValues.motive_range C M H(em_cval middle)envC phi g pre target s prefix count slot' tailScoped argsScoped base xs fit)
    as[fvs[leaf[opened range]]].
  destruct(SourceConstructedGeneratedReading.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target(genNumParams g+s)fvs leaf
    cb fit targetAt lower ltac:(lia)opened)as[indexFits[indexTypes majorReading]].
  rewrite(GeneratedClassMinor.motive_selected C M g(passReading q)xs c s
    ltac:(unfold GeneratedCallData.classOf;rewrite(nth_error_nth _ _ 0 targetAt);exact slot')).
  apply(range is(proj2(indexFits is)fitted)major).
  unfold ST in majorReading;rewrite(majorReading is fitted);exact memberValue.
Qed.
End Constructed.
End SourceConstructedMotiveRange.
Print Assumptions SourceConstructedMotiveRange.checked.
