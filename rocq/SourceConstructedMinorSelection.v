(** The selected actual prefix minor has its generated type at full rule depth, with every required input scope derived from acceptance. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMinorSelection.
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
Theorem checked:forall c j cv nf,c<length recs->
  nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)->
  let target:=GeneratedCallData.classOf(passReading q)c in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  exists pos meta ty,
  classMinorSlot(passReading q)target(cv_name(ctorVal x))=ret(pos,meta) /\
  minorTy g target x(length(genPrefix g))=Some ty /\
  Scoped(length(genPrefix g))ty /\
  P.mem C(GeneratedClassMinor.minorValue C M g(passReading q)xs c j)
    (interp(em_cval middle)envC phi(HoleMonotonicity.consList xs base)(readAt(length(genPrefix g))ty)) /\
  Scoped(length(genPrefix g))(ctorDeclared x) /\Scoped(length(genPrefix g))(ctorWalked x) /\
  (forall a,In a(majorArgs(nth target(genClasses g)defaultMajor))->Scoped(length(genPrefix g))a) /\
  (exists position,motiveSlot(mkClassRead(genSlots g)[])target=Some position /\genNumParams g+position<length(genPrefix g)) /\
  (forall i t tele,nth_error(ctorKinds x)i=Some(FieldRecursive t tele)->
    exists position,motiveSlot(mkClassRead(genSlots g)[])t=Some position /\genNumParams g+position<length(genPrefix g)) /\
  nth_error pre(genNumParams g+pos)=Some ty /\ReadNameSupport.resolves envC ty=true.
Proof.
  intros c j cv nf cb selected target x.
  destruct(SourceConstructedMinorInputs.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[pos[meta[slot[inside[functional[declared[walked[arguments[order ctorRun]]]]]]]]].
  fold target x in slot,inside,functional,declared,walked,arguments,ctorRun.
  pose proof(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as slots.
  pose proof(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as prefix.
  pose proof(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as prefixValue.
  assert(count:length(genParams g)=genNumParams g).
  { rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts),
      (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
    rewrite(SourcePassContextParameters.checked _ _ _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)context).
    destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[_[_[np[len rest]]]];rewrite len,np;reflexivity. }
  assert(scopeAndSupport:ConstructorU4Slots.FieldsScoped 0 pre /\
    ResolvedBlockValues.FieldsResolve envC(FlatTelescopeAccessibility.readFields 0 pre)).
  { destruct(nth c recs SourceTargetClasses.defaultRow)as[rcv[major rhss]]eqn:row.
    assert(atRow:nth_error recs c=Some(rcv,(major,rhss)))by(rewrite <-row;apply nth_error_nth';exact cb).
    destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
      (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
      (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as[_[_ aligned]].
    destruct(aligned c rcv major rhss atRow)as[rc[incoming[t[recAt[targetAt[typeRun majorAt]]]]]].
    split.
    - exact(GeneratedPrefixClosed.checked_prefix_scope _ _ _ _ _ _ _ _ _ prefix prefixValue
      (proj1(SourceConstructedGenerator.closed C M H env old prior mode fuel decl raw q out result
        nested block recs g pre gens facts))typeRun).
    - rewrite <-prefixValue;exact(GeneratedRuleDomains.checked_prefix _ _ _ _ _ _ _ _ typeRun). }
  destruct scopeAndSupport as[scope support].
  destruct(ClassMotiveOrder.minor_before _ _ _ _ _ order slot)as[[mpos[motive before]]others].
  assert(motiveRange:fvarRange(motVar g target)<=genNumParams g+pos).
  { unfold motVar,slotVar;rewrite slots;change(motiveSlot(mkClassRead(readSlots(passReading q))[])target=Some mpos)in motive.
    rewrite motive;cbn[fvarRange];lia. }
  assert(rowMotives:forall row,In row(GeneratedSlotList.rows x)->fvarRange(motVar g(fst(snd row)))<=genNumParams g+pos).
  { intros[i[t tele]]member;destruct(GeneratedSlotList.rows_member _ _ _ _ member)as[ib kind].
    destruct(ClassMotiveOrder.fields_before _ _ _ _ _ _ _ _ _ _ _ order ctorRun slot i t tele kind)as[position[found bounded]].
    unfold motVar,slotVar;cbn[fst snd];rewrite slots.
    change(motiveSlot(mkClassRead(readSlots(passReading q))[])t=Some position)in found;rewrite found;cbn[fvarRange];lia. }
  destruct(GeneratedMinorNameSelection.selected C M H(em_cval middle)envC phi g pre(passReading q)pos target x meta
    slots prefix count slot functional inside scope ltac:(destruct declared;lia)ltac:(destruct walked;lia)motiveRange
    ltac:(intros a ha;destruct(arguments a ha);lia)rowMotives base xs fit)
    as[ty[tyAt[tyScope[generated member]]]].
  assert(bound:genNumParams g+pos<length pre)by(apply nth_error_Some;rewrite tyAt;discriminate).
  exists pos,meta,ty;split;[exact slot|split].
  - rewrite prefixValue;exact generated.
  - split;[rewrite prefixValue;destruct tyScope;split;lia|split].
    + rewrite(GeneratedClassMinor.minor_selected C M g(passReading q)xs c j pos meta
        ltac:(rewrite slots;exact slot)),prefixValue;exact member.
    + split;[rewrite prefixValue;destruct declared;split;lia|split].
      * rewrite prefixValue;destruct walked;split;lia.
      * split;[intros a ha;rewrite prefixValue;destruct(arguments a ha);split;lia|split].
        -- exists mpos;split;[rewrite slots;exact motive|rewrite prefixValue;lia].
        -- split.
           ++ intros i t tele kind;destruct(ClassMotiveOrder.fields_before _ _ _ _ _ _ _ _ _ _ _ order ctorRun slot i t tele kind)
             as[position[found bounded]].
              exists position;split;[rewrite slots;exact found|rewrite prefixValue;lia].
           ++ split;[exact tyAt|exact(GeneratedMinorNameSupport.selected pre 0 envC _ _ support tyAt)].
Qed.
End Constructed.
End SourceConstructedMinorSelection.
Print Assumptions SourceConstructedMinorSelection.checked.
