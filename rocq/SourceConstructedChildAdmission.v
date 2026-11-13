(** Actual accepted prefix and pass execution discharge the current-model
    premises for extending an admitted stack with a candidate family. *)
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
  SourceConstructedNodeState SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedChildAdmission.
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
Theorem checked:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  let ns:=SourcePosTree.forest trees in let par:=SourceNodeParents.pointers trees in
  let datum:=SourceNodeAdmissible.datum envC own allBlocks ns in
  let psi:=SourceNodeAdmissible.levels envC ns phi in
  let frame:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs in
  let Val:=SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root in
  forall b G sigma Y owner',
  let t:=SourceNodeOwners.entry ns b in let prog:=SourcePosTree.ancestor t in
  let news:=SourceNodeOwners.group next t in let d:=datum b in let u:=psi b in
  let rho:=SourceNodeAdmissible.keyFrame C M H(em_cval middle)envC next phi base prog sigma(keyArgs(SourcePosTree.key t))in
  let vals:=StoredGroupValues.values C M H d u(SourcePosTree.group t)rho Y in
  let bigger:=NestedRecursion.addOwn C M G b(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u(frame b))Y in
  0<b->b<=length ns->Val(SourceNodeOwners.owner ns par b)G prog sigma->
  Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u rho)Y->
  Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars next root(rev news++prog)))
    (HoleMonotonicity.consList vals sigma)->
  (forall i,owner' i=if i<?length prog then SourceNodeOwners.owner ns par b i else b)->
  Val owner' bigger(rev news++prog)(HoleMonotonicity.consList vals sigma).
Proof.
  intros phi base xs trees fit execution ns par datum psi frame Val b G sigma Y owner' t prog news d u rho vals bigger
    positive bound accepted typed satisfied owners.
  exact(SourceNodeChildAdmission.checked C M H TupleExt envC middle next own currentPresentations
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.signatures C M H _ _ _ currentSigned)
    (SourceSignedContext.syntax C M H _ _ _ currentSigned)(SourceSignedContext.readings C M H _ _ _ currentSigned)
    (SourceSignedContext.levels C M H _ _ _ currentSigned)
    (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))ns par phi base xs root
    (proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit))
    (SourceConstructedTrueContexts.parameters C M H env old mode fuel decl raw q out result)
    (SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)
    (fun t inside=>SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (fun t inside=>SourceConstructedNodeState.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (fun t inside=>SourceConstructedNodeState.contexts C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    b G sigma Y owner' positive bound accepted typed satisfied owners).
Qed.
End Constructed.
End SourceConstructedChildAdmission.
Print Assumptions SourceConstructedChildAdmission.checked.
