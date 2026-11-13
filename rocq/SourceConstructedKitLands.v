(** Actual candidate landing is the concrete node kit's Lands relation.
    In a deeper node, derived all-width admission agreement transports
    its stored carrier to the clause pinned at true-frame indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts BlockCheckedFrames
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
  SourceConstructedNodeKit SourceCallCandidateLanding SourceTargetClasses StoredPinnedCarrier StoredNestedClause NestedClause NestedNodeCalls
  NestedPosDeriv StoredNestKit SourceConstructedNodeTop SourceConstructedNodeAdmission SourceConstructedTrueTransfer SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedKitLands.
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
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Variables(nested:bool)(table:list NestCtorNf)(rd:ClassRead)(initial:list TargetMajor)(cvs:list ConstantVal)
  (block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)table rd initial cvs block recs g pre gens.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation allBlocks:=(SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentPresentations:=(StoredPresentationVisibility.presentations C M H envC(em_cval middle)
  (SourceSignedContext.recorded C M H _ _ _ currentSigned)).
Variables(phi:Name->nat)(base:nat->V)(xs:list V)(trees:list NestedPositivity.PosTree).
Hypothesis prefixFit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Hypothesis execution:SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees.
Local Abbreviation ns:=(SourcePosTree.forest trees).
Local Abbreviation par:=(SourceNodeParents.pointers trees).
Local Abbreviation datum:=(SourceNodeAdmissible.datum envC own allBlocks ns).
Local Abbreviation psi:=(SourceNodeAdmissible.levels envC ns phi).
Local Abbreviation frame:=(SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs).
Local Abbreviation Adm:=(SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks ns phi base xs root par).
Local Abbreviation baseKit:=(SourceConstructedNodeKit.kit C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees prefixFit execution).
Local Abbreviation component:=(SourceCallCandidateLanding.component C M H envC middle own currentPresentations ns(passShape q)recs).
Theorem checked:forall caller m idx j fs c b is y,
  component c b<StoredLfpDatum.width(datum b)->
  (forall G rho,Adm caller G rho->forall Y,
    Tuples.InTupleSpace C M(StoredLfpDatum.level(datum caller)(psi caller))(StoredLfpDatum.width(datum caller))
      (StoredLfpDatum.indices C M H(datum caller)(psi caller)(frame caller))Y->
    StoredLfpDatum.Fits C M H(datum caller)(psi caller)rho Y idx m j fs->
    SourceCallCandidateLanding.Landing C M H envC middle next own currentPresentations ns par phi base xs root
      (passShape q)recs caller c b is y G Y)->
  NestedNodeCalls.Lands C M baseKit caller m idx j fs b(component c b)
    (SourceNodeAdmissible.point C M envC own allBlocks ns phi b(component c b)is)y.
Proof.
  intros caller m idx j fs c b is y member uniform.
  unfold NestedNodeCalls.Lands;intros G rho admitted Y typed fitted.
  destruct(uniform G rho admitted Y typed fitted)as[ownCase|[outer|[deeper[bounded[rho'[accepted landed]]]]]].
  - left;exact ownCase.
  - right;left;exact outer.
  - right;right;split;[exact deeper|split;[exact bounded|exists rho';split;[exact accepted|]]].
    change(P.mem C y(P.app C M(NestedClause.carrier C M
      (StoredNestedClause.clause C M H(datum b)(psi b)(StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)))rho'(component c b))
      (SourceNodeAdmissible.point C M envC own allBlocks ns phi b(component c b)is))).
    pose proof(proj2(SourceConstructedNodeAdmission.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
      phi base xs trees prefixFit execution b bounded _ rho' accepted))as equalIndices.
    rewrite(StoredPinnedCarrier.equal C M H(datum b)(psi b)rho' _ equalIndices(component c b)member).
    exact landed.
Qed.
End Constructed.
End SourceConstructedKitLands.
Print Assumptions SourceConstructedKitLands.checked.
