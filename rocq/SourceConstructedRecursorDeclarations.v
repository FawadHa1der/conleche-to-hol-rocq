(** Actual returned recursor declarations carry the checked freshness,
    scope and closed type semantics needed by named installation. These
    facts come from the retained source type loop and constructed checker. *)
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
  RecursorBatchFacts ClassFieldBounds MotiveSlotFacts RecursiveSlotModel GeneratedCallData GeneratedPrefixClosed GeneratedDeclarationTyping SourceServices BlockRecursorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRecursorDeclarations.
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
Theorem checked:forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->
  BlockRecursorFacts.ConstantChecked(CoreKnot.opsAt mode fuel)envC cv /\
  forall phi rho,WellDenoted(em_cval middle)envC phi rho(cv_type cv) /\
    IsTy(interp(em_cval middle)envC phi rho(cv_type cv)).
Proof.
  intros c cv major rhss row.
  destruct(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))as[_[_ aligned]].
  destruct(aligned c cv major rhss row)as[rc[incoming[target[recAt[targetAt[typeRun majorAt]]]]]].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ typeRun)
    as[_[_[_[_[_[_[validated rest]]]]]]].
  split;[exact validated|].
  apply(GeneratedDeclarationTyping.type_sound envC middle(CoreKnot.opsAt mode fuel));[| |exact validated].
  - intros phi e ty run;exact(SourceServices.infer envC middle(CoreKnot.pureKnot mode fuel)
      (fun psi=>NestedConstructorConstruction.middle_calls C M H env old mode fuel decl raw q out result psi mode fuel verified)
      phi 0 e ty run).
  - intros phi ty u run;exact(SourceServices.sort envC middle(CoreKnot.pureKnot mode fuel)
      (fun psi=>NestedConstructorConstruction.middle_calls C M H env old mode fuel decl raw q out result psi mode fuel verified)
      phi 0 ty u run).
Qed.
Theorem unique:NoDup(map(fun entry=>cv_name(fst entry))recs).
Proof.
  pose proof(proj1(proj2(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))))as names.
  rewrite map_map in names;rewrite names.
  exact(RecursorBatchFacts.pins_unique _ _(SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)).
Qed.
Theorem fresh:forall entry,In entry recs->Env_find envC(cv_name(fst entry))=None.
Proof.
  intros[cv[major rhss]]inside;apply In_nth_error in inside as[c row].
  exact(proj1(proj1(checked c cv major rhss row))).
Qed.
End Constructed.
End SourceConstructedRecursorDeclarations.
Print Assumptions SourceConstructedRecursorDeclarations.checked.
Print Assumptions SourceConstructedRecursorDeclarations.unique.
