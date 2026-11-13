(** Every returned class selects an actually recorded family and a real
    mutual member. Its full stored clause is supplied by the constructed
    model, independently of the current prefix valuation. *)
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
  SourceCallCandidateLanding StoredGroupCoordinates NestedStageReadings SourceReturnedClassPoint SourceClassPoint.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassStorage.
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
Theorem checked:forall ns c b,c<length recs->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs ns c b->
  let d:=SourceCanonicalClasses.datum own allBlocks envC recs c in
  In d allBlocks /\SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c<StoredLfpDatum.members d.
Proof.
  intros ns c b cb related d.
  destruct related as[[zero[k ownMajor]]|[positive[bounded[run matched]]]].
  - unfold d,SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite ownMajor;split.
    + exact(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta).
    + pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
        (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
      destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c k cb ownMajor)
        as[bound[target metadata]].
      unfold SourceCanonicalClasses.member,SourceTargetClasses.member;rewrite ownMajor,target.
      change(k<length(ctxNames ctx)).
      rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))).
      unfold InductiveBlocks.memberNames;rewrite length_map;exact bound.
  - destruct(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result)
      as[inds[containers groups]].
    destruct(SourceNodeMatchReindex.replay ctx(Env_find envC)inds containers groups
      (CoreKnot.opsAt mode fuel)(passEnv q)envC(CoreKnot.opsAt mode fuel)(passShape q)(map cv_type(passFormers q))
      (SourceTargetClasses.major recs c)(SourceNodeOwners.entry ns b)run matched)as[replayed matching].
    destruct(SourceMatchedNodeMetadata.checked_at C M H envC next(em_cval middle)own currentPresentations
      (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.syntax C M H _ _ _ currentSigned)
      (SourceSignedContext.readings C M H _ _ _ currentSigned)
      (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))(CoreKnot.opsAt mode fuel)(passShape q)
      (map cv_type(passFormers q))recs c ns b(fun _=>0)positive replayed matching)
      as[recorded[family[member[bound rest]]]].
    change(d=SourceNodeAdmissible.datum envC own allBlocks ns b)in family.
    change(SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c=
      SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c)))in member.
    rewrite family,member;exact(conj recorded bound).
Qed.
Theorem clause:forall ns c b,c<length recs->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs ns c b->
  StoredLfpDatum.Clause C M H(SourceCanonicalClasses.datum own allBlocks envC recs c)(em_cval middle).
Proof.
  intros ns c b cb related.
  exact(StoredContainerCoverage.clauses C M H(em_cval middle)currentPresentations _
    (proj1(checked ns c b cb related))).
Qed.
End Constructed.
End SourceConstructedClassStorage.
Print Assumptions SourceConstructedClassStorage.checked.
Print Assumptions SourceConstructedClassStorage.clause.
