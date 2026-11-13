(** The actual outside class preserves the ordered constructor list of
    its reached stored family. Lookup identity recovers each selected
    constructor and field count, independently of semantic injection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor BlockRecCheck NestedPosDeriv CoreKnot BlockHoleFacts BlockCheckedFrames
  NestedConstructorConstruction NestedStoredDatum NestedPassFacts SourceSignedFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceReflectedNodeContexts
  SourceSignedContext StoredPresentationVisibility SourceNodeReadyMotive SourceForestReadiness
  SourceNodeContextMotive SourceNodeReadback SourceNodeValuation SourcePosTree SourceStackBindings
  SourceIndependentContextReflection SourcePassVisitForest SourceVariableBindings
  InstalledMinorConstructor OpenSyntaxFacts GeneratedPrefixClosed AcceptedBlockFrames SourceKnot
  SourceRecursorWitness HoleMono FlatTeleAcc StoredLfpDatum StoredContainerCoverage
  SourceConstructedTrueContexts SourceReflectedTrueParameters SourceConstructedNodeData SourceExecutedNodeRuns
  SourceNodeList SourceNodeParameterExtension LevelCompare SourceNodeRuns SourceFrame SourceNodeAdmission
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop
  SourceConstructedRootCandidate SourceConstructedOutsideCandidate SourceConstructedNodeAdmission SourceDirectCallee
  NestedRootData NestedVisitRoots NestedVisitOrder StoredConstructorReading SourceNodeCoordinates
  SourceExecutedCallVisit SourceModelExtension SourceClaims ConstructorFieldDomains CtorReturn FieldInvariants
  SourceClassConstructorEntries SourceOutsideClassMetadata SourceReturnedClassRows SourceCanonicalNodeGroup StoredGroupCoordinates StoredContainerGroup SourceConstructedCallFacts SourceCallDirectTarget SourceReturnedClassCoverage CallLeafReadback NestedFieldLeaf
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOutsideEntries.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck NestedPositivity.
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
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)(passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation allBlocks:=(SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentPresentations:=(StoredPresentationVisibility.presentations C M H envC(em_cval middle)
  (SourceSignedContext.recorded C M H _ _ _ currentSigned)).
Local Definition actual:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Proof. rewrite <-(SourceConstructedCallFacts.parameters C M H env old mode fuel decl raw q out result);exact facts. Defined.
Theorem checked:forall trees c b,
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->c<length recs->0<b->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs(SourcePosTree.forest trees)c b->
  let ns:=SourcePosTree.forest trees in
  let d:=SourceNodeAdmissible.datum envC own allBlocks ns b in
  let m:=SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c))in
  length(majorCtors(SourceTargetClasses.major recs c))=StoredLfpDatum.constructorCount d m /\
  forall j cv np nf,j<StoredLfpDatum.constructorCount d m->
  StoredConstructorReading.Entry C M H d(passEnv q)m j cv np nf->
  nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf).
Proof.
  intros trees c b execution cb positive related ns d m.
  destruct related as[[zero rest]|[positive'[bounded[oldRun matched]]]];[lia|].
  pose proof(SourceNodeOwners.entry_in ns b positive bounded)as inside.
  pose proof(proj1(Forall_forall _ _)(SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)
    _ inside)as run.
  destruct(SourceCanonicalNodeGroup.selected C M H envC next(em_cval middle)own currentPresentations
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)
    (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))(SourceNodeOwners.entry ns b)run)
    as[_[recorded group]].
  assert(selected:d=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key(SourceNodeOwners.entry ns b))))
    by(apply SourceNodeCoordinates.datum;exact positive).
  change(In(SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key(SourceNodeOwners.entry ns b))))allBlocks)in recorded.
  change(StoredContainerGroup.Facts next
    (SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key(SourceNodeOwners.entry ns b))))
    (hiAt next(length(SourcePosTree.ancestor(SourceNodeOwners.entry ns b))))
    (keyLevels(SourcePosTree.key(SourceNodeOwners.entry ns b)))
    (keyArgs(SourcePosTree.key(SourceNodeOwners.entry ns b)))(SourcePosTree.group(SourceNodeOwners.entry ns b)))in group.
  rewrite <-selected in recorded,group.
  assert(inNames:In(majorInd(SourceTargetClasses.major recs c))(StoredLfpDatum.names d)).
  { apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact(proj1(proj2 matched)). }
  destruct(StoredGroupCoordinates.member V d(majorInd(SourceTargetClasses.major recs c))
    (StoredContainerCoverage.names_length C M H(em_cval middle)currentPresentations d recorded)inNames)
    as[member named].
  change(m<StoredLfpDatum.members d)in member.
  change(StoredLfpDatum.member d m=majorInd(SourceTargetClasses.major recs c))in named.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)facts c cb)as[target[targetBound[targetAt[row[inClasses rest]]]]].
  destruct(SourceOutsideClassMetadata.pass _ _ _ _ _ passed _ _ context _ _ _
    (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)_ inClasses(proj1 matched))
    as[external[nonquot[count container]]].
  assert(outside:Name_mem(majorInd(SourceTargetClasses.major recs c))(ctxNames ctx)=false).
  { rewrite(proj1(SourceConstructedCallFacts.shapes C M H env old mode fuel decl raw q out result));exact external. }
  rewrite(proj1(proj2(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))
    (majorInd(SourceTargetClasses.major recs c))outside)in container.
  destruct(SourceClassConstructorEntries.checked V envC next d
    (StoredContainerCoverage.block_metadata envC next allBlocks(SourceSignedContext.coverage C M H _ _ _ currentSigned)d recorded)
    (SourceTargetClasses.major recs c)m member named container)as[lengths entries].
  split;[exact lengths|intros j cv np nf jbound entry;apply(entries j cv np nf jbound)].
  exact(SourceModelExtension.lookup _ _ _ _
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)_ _
    (StoredConstructorReading.lookup C M H d(passEnv q)m j cv np nf entry)).
Qed.
End Constructed.
End SourceConstructedOutsideEntries.
Print Assumptions SourceConstructedOutsideEntries.checked.
