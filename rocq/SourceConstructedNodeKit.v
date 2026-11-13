(** A fully constructed base node kit for the accepted pass forest.
    Its predecessor set is empty; actual generated calls are attached
    separately by NestedNodeCalls.kit after their landing theorem. *)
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
  NestedPosDeriv StoredNestKit SourceConstructedNodeTop SourceConstructedNodeAdmission SourceConstructedTrueTransfer SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedNodeKit.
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
Definition kit:@NestedRecursion.Kit V(nat->V)C M.
Proof.
  refine(StoredNestKit.kit C M H TupleExt TreeMeta(em_cval middle)(S(length ns))datum psi frame
    (SourcePosTree.depth ns)(SourcePosTree.depthBound ns)(SourcePosTree.depth_bounded ns)
    Adm(fun _=>P.empty C M) _ _ _ _ _).
  - intros [|i] bound;apply(StoredContainerCoverage.clauses C M H(em_cval middle)currentPresentations).
    + exact(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta).
    + apply(SourceNodeList.selected_recorded V own allBlocks envC).
      exact(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta).
  - exact(SourceConstructedNodeAdmission.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
      phi base xs trees prefixFit execution).
  - intros b bound G valid rho admitted Y typed order idx c j fs component fitted.
    exact(SourceConstructedTrueTransfer.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
      phi base xs trees prefixFit execution G valid b bound rho admitted Y typed order idx c j fs component fitted).
  - intros b bound G rho admitted Y typed c idx j fs component index fitted u impossible.
    exact(False_rect _ (P.not_mem_empty M H u impossible)).
  - exact(SourceConstructedNodeTop.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
      phi base xs trees prefixFit execution).
Defined.
End Constructed.
End SourceConstructedNodeKit.
Print Assumptions SourceConstructedNodeKit.kit.
