(** The actual accepted constructor Result realizes every full-carrier
    candidate as the computed source valuation, at root and reached groups. *)
From Stdlib Require Import Lists.List.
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
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
From ConLeche Require Import NestedPosDeriv SourceStoredCarrierValuation SourceConstructedNodeState SourceRootMemberHole
  SourceConstructedOwnParameters StoredGroupValues SourceRootValuation SourceConstructedRootAdmission NestedStoredHoleContext SourceFoundation SourceStoredFoundation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCarrierValuation.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall NestedPositivity.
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
Theorem root_value:forall phi base xs,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  StoredLfpDatum.frame C M H own phi(SourceRootValuation.parameters ctx base xs)
    (StoredLfpDatum.carrier C M H own phi(SourceRootValuation.parameters ctx base xs))=
  SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs[].
Proof.
  intros phi base xs fit.
  pose proof(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta)as recorded.
  apply TupleExt;apply(SourceStoredCarrierValuation.root C M H envC middle ctx own
    (StoredContainerCoverage.clauses C M H(em_cval middle)currentPresentations own recorded)
    (SourceSignedContext.signatures C M H _ _ _ currentSigned own recorded)
    (SourceSignedContext.syntax C M H _ _ _ currentSigned own recorded)
    (SourceSignedContext.levels C M H _ _ _ currentSigned own recorded)eq_refl eq_refl
    (SourceConstructedRootAdmission.common C M H env old mode fuel sourceNp decl raw q out result shape)).
  - exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)))))).
  - exact(NestedStoredHoleContext.parameters_bound C M H env old mode fuel decl raw q out result
      (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)))verified).
  - exact(proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit)).
  - exact(NestedStoredDatum.parameters C M H env old mode fuel decl raw q out result phi).
  - exact(SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit).
Qed.
Theorem node:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  let d:=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let rho:=SourceNodeList.nodeFrame C M H(em_cval middle)envC ctx phi base xs t in
  let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in let ds:=keyArgs(SourcePosTree.key t)in
  let grp:=SourcePosTree.group t in
  HoleMonotonicity.consList(StoredGroupValues.values C M H d psi grp rho(StoredLfpDatum.carrier C M H d psi rho))
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs prog)=
  SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros phi base xs trees t fit execution inside d psi rho prog us ds grp.
  pose proof(SourceStoredCarrierValuation.node C M H envC middle next own currentPresentations
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.signatures C M H _ _ _ currentSigned)
    (SourceSignedContext.syntax C M H _ _ _ currentSigned)(SourceSignedContext.readings C M H _ _ _ currentSigned)
    (SourceSignedContext.levels C M H _ _ _ currentSigned)TupleExt
    (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))t phi base xs
    (proj1(Forall_forall _ _)(SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)t inside)
    (proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit))
    (SourceConstructedTrueContexts.parameters C M H env old mode fuel decl raw q out result)
    (proj1(SourceConstructedNodeState.contexts C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside))
    (SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (SourceConstructedNodeState.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside))as equal.
  rewrite <-(SourceContextValuation.node_frame C M H(em_cval middle)envC ctx(Env_find envC)phi base xs),
    <-(SourceContextValuation.true_value C M H(em_cval middle)envC ctx(Env_find envC)phi base xs)in equal.
  rewrite <-(SourceContextValuation.true_value C M H(em_cval middle)envC ctx(Env_find envC)phi base xs)in equal.
  exact equal.
Qed.
End Constructed.
End SourceConstructedCarrierValuation.
Print Assumptions SourceConstructedCarrierValuation.node.
