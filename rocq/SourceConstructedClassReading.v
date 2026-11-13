(** Stored class syntax, frozen readings and parameter satisfaction are derived
    from the prior foundation and actual accepted constructor result. *)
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
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator GeneratedPrefixClosed CtorReturn FieldInvariants SourceNodeValuation SourceConstructedClassContext SourceConstructedClassParameters SourceConstructedFormerSignatures
  SourceMatchedParameterClassData SourceMatchedNodeMetadata StoredFormerSyntax SourceConstructedNodeState SourcePassVisitForest
  SourceNodeAdmissible SourceNodeOwners SourceNodeCoordinates SourceNodeMatchReindex SourceNodeRuns NestedContextReindex NestedPosReindex
  SourceExecutedNodeScopes SourceNodeScopes NestedPosDeriv SourceConstructedOutsideClassData
  SourceConstructedOwnClass SourceConstructedOwnParameters FittedSpine SourceReturnedOwnMetadata
  SourceCallCandidateLanding StoredGroupCoordinates NestedStageReadings SourceReturnedClassPoint SourceClassPoint SourceConstructedClassStorage SourceConstructedPassForest StoredLevelSyntax NestedStoredLevelSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassReading.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall.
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
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentPresentations:=(StoredPresentationVisibility.presentations C M H envC(em_cval middle)
  (SourceSignedContext.recorded C M H _ _ _ currentSigned)).
Theorem stored:forall c,c<length recs->
  In(SourceCanonicalClasses.datum own allBlocks envC recs c)allBlocks /\
  SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c<
    StoredLfpDatum.members(SourceCanonicalClasses.datum own allBlocks envC recs c).
Proof.
  intros c cb;destruct(SourceConstructedPassForest.checked C M H env old prior mode fuel decl raw q out result)
    as[trees[recorded[execution[visits coverage]]]].
  destruct(coverage envC nested block recs g pre gens facts c cb)as[b related].
  exact(SourceConstructedClassStorage.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts _ c b cb related).
Qed.
Theorem recorded:forall c,In(SourceCanonicalClasses.datum own allBlocks envC recs c)allBlocks.
Proof.
  intro c;unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum.
  pose proof(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta)as ownRecorded.
  destruct(majorMember(SourceTargetClasses.major recs c));[exact ownRecorded|].
  unfold SourceCanonicalClasses.outside.
  destruct(StoredFamilySelection.select envC allBlocks(majorInd(SourceTargetClasses.major recs c)))as[d|]eqn:selected;
    [|exact ownRecorded].
  unfold StoredFamilySelection.select in selected.
  destruct(Env_find envC(majorInd(SourceTargetClasses.major recs c)))as[ci|];[destruct ci;try discriminate|discriminate].
  apply find_some in selected;exact(proj1 selected).
Qed.
Theorem syntax:forall c,StoredLevelSyntax.Holds(SourceCanonicalClasses.datum own allBlocks envC recs c).
Proof.
  intro c;exact(SourceSignedContext.level_syntax C M H _ _ _ currentSigned _(recorded c)).
Qed.
Theorem clause:forall c,c<length recs->
  StoredLfpDatum.Clause C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)(em_cval middle).
Proof.
  intros c cb;exact(StoredContainerCoverage.clauses C M H(em_cval middle)currentPresentations _(proj1(stored c cb))).
Qed.
Theorem bounded:forall c,c<length recs->SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c<
  StoredLfpDatum.width(SourceCanonicalClasses.datum own allBlocks envC recs c).
Proof.
  intros c cb;eapply Nat.lt_le_trans;[exact(proj2(stored c cb))|].
  exact(StoredLfpDatum.members_first C M H _(em_cval middle)(clause c cb)).
Qed.
Theorem parameters:forall phi base xs c,c<length recs->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  StoredLfpDatum.ParameterSat C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)
    (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
Proof.
  intros phi base xs c cb fit.
  destruct(majorMember(SourceTargetClasses.major recs c))as[k|]eqn:ownMajor.
  - unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum,
      SourceCanonicalClasses.levels,SourceTargetClasses.levels,
      SourceCanonicalClasses.frame,SourceTargetClasses.frame;rewrite ownMajor.
    pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
    pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)context)as params.
    pose proof facts as actual;rewrite params in actual.
    pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context))))as number.
    pose proof(SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested(passTable q)(passReading q)(passClasses q)(passFormers q)
      block recs g pre gens base xs actual fit)as ownSat.
    unfold SourceRootValuation.parameters in ownSat;rewrite number in ownSat;exact ownSat.
  - apply(SourceConstructedClassParameters.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb ownMajor);[|exact fit].
    exact(proj1(proj2(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit))).
Qed.
End Constructed.
End SourceConstructedClassReading.
Print Assumptions SourceConstructedClassReading.syntax.
Print Assumptions SourceConstructedClassReading.parameters.
