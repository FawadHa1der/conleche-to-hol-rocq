(** Every returned recursor declaration has the exact constructed graph
    type with its actual generated motive. This includes stored index
    projection in Prop and derives all scope and class metadata from checks. *)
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
  RecursorBatchFacts ClassFieldBounds MotiveSlotFacts RecursiveSlotModel GeneratedCallData GeneratedPrefixClosed.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCurriedType.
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
Theorem checked:forall phi base c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->
  interp(em_cval middle)envC phi base(cv_type cv)=
  GeneratedClassRecursorValue.type C M H own allBlocks(em_cval middle)envC(passShape q)recs pre phi base
    (GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi)c.
Proof.
  intros phi base c cv major rhss row.
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as[_[_ aligned]].
  destruct(aligned c cv major rhss row)as[rc[incoming[target[recAt[targetAt[typeRun majorAt]]]]]].
  pose proof(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes)as[classCount[_ targetBounds]].
  pose proof(proj1(Forall_forall _ _)targetBounds target(nth_error_In _ _ targetAt))as targetBound.
  destruct(MotiveSlotFacts.motiveSlot_exists(passReading q)target ltac:(rewrite <-classCount;exact targetBound))as[s slot].
  assert(slot':motiveSlot(mkClassRead(genSlots g)[])target=Some s).
  { rewrite(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact slot. }
  assert(prefix:prefixBinders g=Some(genPrefix g)).
  { rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts). }
  assert(count:length(genParams g)=genNumParams g).
  { rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
      (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
    rewrite(SourcePassContextParameters.checked _ _ _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)context).
    destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[_[_[np[len rest]]]];rewrite len,np;reflexivity. }
  destruct(SourceConstructedGenerator.closed C M H env old prior mode fuel decl raw q out result
    nested block recs g pre gens facts)as[closed formerClosed].
  assert(formerBound:target<length(genFormerTys g)).
  { rewrite(ClassFieldBounds.resultMapM_length _ _ _ _ _(SourceRecursorWitness.formers _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)),
      (ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts));exact targetBound. }
  destruct(GeneratedCheckedSignature.checked C M H(em_cval middle)envC phi(CoreKnot.opsAt mode fuel)g
    (InductiveBlocks.blockK(passShape q))rc incoming target cv s typeRun prefix count closed
    (GeneratedPrefixClosed.nth_closed _ _ _ formerClosed formerBound)slot')as[ifs[maj[opened signature]]].
  rewrite(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)in opened,signature.
  unfold ST;rewrite(signature base);unfold GeneratedClassRecursorValue.type.
  apply(RecursiveSlotModel.types_congr C M H(em_cval middle)envC phi);intros xs fit.
  assert(size:length xs=length pre).
  { rewrite(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit),ConstructorFieldInvariants.readFields_length;reflexivity. }
  assert(lower:InductiveBlocks.bs_nP(passShape q)<=length pre).
  { destruct(MotiveSlotFacts.prefix_motive g pre target s
      (SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)count slot')as[ty[selected more]].
    assert(genNumParams g+s<length pre)by(apply nth_error_Some;rewrite selected;discriminate).
    rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)in H0;lia. }
  destruct(SourceConstructedGeneratedReading.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target(length pre)ifs maj
    cb fit targetAt lower ltac:(lia)opened)as[indexFits[indexTypes majorReading]].
  replace(firstn(length pre)xs)with xs in indexFits,indexTypes,majorReading by(rewrite <-size,firstn_all;reflexivity).
  rewrite indexTypes;unfold GeneratedClassRecursorValue.typeAt.
  apply(RecursiveSlotModel.types_congr C M H);intros ys fitted.
  unfold ST in majorReading;rewrite(majorReading ys fitted);apply piV_congr;intros v memberValue.
  rewrite(GeneratedClassMinor.bound_tagged C M H).
  unfold GeneratedClassMinor.motive.
  rewrite(GeneratedClassMinor.motive_selected C M g(passReading q)xs c s
    ltac:(unfold GeneratedCallData.classOf;rewrite(nth_error_nth _ _ 0 targetAt);exact slot')).
  unfold GeneratedClassMinor.arity,GeneratedClassRecursorValue.point,SourceClassPoint.point.
  pose proof(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as clause.
  pose proof(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as parameters.
  pose proof(SourceConstructedClassReading.bounded C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as bounded.
  rewrite(StoredIndexProjection.fitted C M H _(em_cval middle)clause _ _ _ ys parameters bounded fitted);reflexivity.
Qed.
End Constructed.
End SourceConstructedCurriedType.
Print Assumptions SourceConstructedCurriedType.checked.
