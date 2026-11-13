(** Actual ordinary-regime recursors and final tables use the proved
    generated step typing. No step-typing or final-model premise remains;
    Prop-to-Type singleton elimination and runtime iota evidence are separate. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOrdinaryModel.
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
Local Definition steps phi xs fit:=SourceConstructedClassStep.checked C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit.
Hypothesis ordinary:SourceRecursorWitness.OrdinaryRegime(passShape q).
Local Definition regime:=SourceRecursorWitness.ordinary_regime _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts ordinary.
Definition recursor:=SourceConstructedRecursorModel.model C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime.
Local Abbreviation recEnv:=(consBlockRecsT(Env_find envC)(passShape q)0 recs envC).
Theorem recursor_growth:EnvironmentGrowth.Grows envC(em_cval middle)recEnv(em_cval recursor).
Proof. exact(SourceConstructedRecursorModel.growth C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime). Qed.
Hypothesis generated:genRecCheck(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)decl=ret recs.
Definition model:EnvModel out:=NestedRecursorTableModel.model C M H env old mode fuel decl raw q out result recs generated recursor.
Theorem extension:SourceModelExtension.Holds recEnv(em_cval recursor)out(em_cval model).
Proof. exact(NestedRecursorTableModel.extension C M H env old mode fuel decl raw q out result recs generated recursor). Qed.
Theorem growth:SourceModelExtension.Holds envC(em_cval middle)out(em_cval model).
Proof. exact(NestedRecursorTableModel.middle_extension C M H env old mode fuel decl raw q out result recs generated recursor recursor_growth). Qed.
Theorem entries:forall c entry,nth_error recs c=Some entry->
  Env_find out(cv_name(fst entry))=Some(CIRec(fst entry)(InductiveBlocks.majorIdxAt(passShape q)c)
    (InductiveBlocks.rulePrefixAt(passShape q)c)
    (tgtStoredRules(Env_find envC)(fst entry)(InductiveBlocks.rulePrefixAt(passShape q)c)(fst(snd entry))(snd(snd entry)))) /\
  forall phi,em_cval model(cv_name(fst entry))phi=value phi c.
Proof.
  intros c entry selected.
  destruct(SourceConstructedRecursorModel.entries C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime c entry selected)as[found assigned].
  split;[exact(SourceModelExtension.lookup _ _ _ _ extension _ _ found)|exact assigned].
Qed.
Theorem data:SourceDataInvariant.Holds out(em_cval model).
Proof. exact(NestedBlockData.installed C M H env old mode fuel sourceNp decl raw q out result model growth
  shape prior verified OccChoice TupleExt TreeMeta). Qed.
End Constructed.
End SourceConstructedOrdinaryModel.
Print Assumptions SourceConstructedOrdinaryModel.model.
Print Assumptions SourceConstructedOrdinaryModel.entries.
Print Assumptions SourceConstructedOrdinaryModel.data.
