(** Actual returned class coordinates are bounded and agree with the
    fixed-call coordinates used by the constructed node predecessor kit. *)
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
  SourceCallCandidateLanding StoredGroupCoordinates NestedStageReadings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassCoordinates.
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
Theorem checked:forall trees c b,
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->c<length recs->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs(SourcePosTree.SourcePosTree.forest trees)c b->
  let ns:=SourcePosTree.SourcePosTree.forest trees in
  let datum:=SourceNodeAdmissible.datum envC own allBlocks ns b in
  let m:=SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c))in
  b<S(length ns) /\m<StoredLfpDatum.width datum /\
  SourceCallCandidateLanding.component C M H envC middle own currentPresentations ns(passShape q)recs c b=m /\
  SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c=m.
Proof.
  intros trees c b execution cb relation ns datum m.
  destruct relation as[[zero[k ownMajor]]|[positive[bounded[oldRun matched]]]].
  - subst b;split;[lia|].
    pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
    destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c k cb ownMajor)
      as[bound[target metadata]].
    pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)))as names.
    assert(kb:k<StoredLfpDatum.members own).
    { change(k<length(ctxNames ctx));rewrite names;unfold InductiveBlocks.memberNames;rewrite length_map;exact bound. }
    assert(named:majorInd(SourceTargetClasses.major recs c)=StoredLfpDatum.member own k).
    { change(majorInd(SourceTargetClasses.major recs c)=nth k(ctxNames ctx)NAnon);rewrite names;exact(proj1(metadata k ownMajor)). }
    assert(unique:NoDup(StoredLfpDatum.names own))by(exact(NestedStageReadings.names_unique C M H env old mode fuel decl raw q out result)).
    assert(component:m=k).
    { unfold m,SourceNodeAdmissible.component,SourceNodeAdmissible.datum,SourceNodeList.datum;rewrite named.
      unfold StoredGroupCoordinates.index,StoredLfpDatum.member.
      rewrite(StoredGroupCoordinates.find_nth _ unique k kb);reflexivity. }
    rewrite component;split.
    + change(k<StoredLfpDatum.width own);rewrite NestedStoredDatum.width;exact kb.
    + split;[exact target|unfold SourceCanonicalClasses.member,SourceTargetClasses.member;rewrite ownMajor;exact target].
  - split;[exact (proj2 (Nat.lt_succ_r _ _) bounded)|].
    pose proof(SourceNodeOwners.entry_in ns b positive bounded)as inside.
    pose proof(proj1(Forall_forall _ _)(SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)
      _ inside)as run.
    pose proof(proj1(SourceNodeMatchReindex.matches ctx(Env_find envC)(CoreKnot.opsAt mode fuel)envC(passShape q)
      (map cv_type(passFormers q))(SourceTargetClasses.major recs c)(SourceNodeOwners.entry ns b))matched)as matching.
    destruct(SourceMatchedNodeMetadata.checked_at C M H envC next(em_cval middle)own currentPresentations
      (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.syntax C M H _ _ _ currentSigned)
      (SourceSignedContext.readings C M H _ _ _ currentSigned)
      (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))(CoreKnot.opsAt mode fuel)(passShape q)
      (map cv_type(passFormers q))recs c ns b(fun _=>0)positive run matching)
      as[recorded[family[member[bound rest]]]].
    split.
    + exact(Nat.lt_le_trans _ _ _ bound(StoredLfpDatum.members_first C M H datum(em_cval middle)
        (StoredContainerCoverage.clauses C M H(em_cval middle)currentPresentations datum recorded))).
    + split;[apply SourceCallCandidateLanding.component_positive;exact positive|exact member].
Qed.
End Constructed.
End SourceConstructedClassCoordinates.
Print Assumptions SourceConstructedClassCoordinates.checked.
