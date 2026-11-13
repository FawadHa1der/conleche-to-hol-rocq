(** The same accepted pass forest is ready at all actual constructor-model
    read-back valuations. Initial satisfaction is derived from the fitted
    returned prefix; every nested step uses reflected old-model checking. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedNodeState.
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
Theorem runs:forall trees,SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  Forall(SourceNodeRuns.Runs(NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))envC next)(SourcePosTree.forest trees).
Proof.
  intros trees execution;apply Forall_forall;intros t inside.
  destruct(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as[run[member[origin scopes]]].
  split;[apply(proj1(SourceConstructorContext.replay C M H env old prior mode fuel decl raw q out result _ _ _));exact run|].
  exact(conj member(conj origin scopes)).
Qed.
Theorem parameters:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  StoredLfpDatum.ParameterSat C M H(SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t)))
    (UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
    (SourceNodeList.nodeFrame C M H(em_cval middle)envC next phi base xs t).
Proof.
  intros phi base xs trees t fit execution inside.
  rewrite(SourceConstructedFullContext.selection C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta),
    <-(SourceContextValuation.node_frame C M H(em_cval middle)envC ctx(Env_find envC)phi base xs t).
  exact(SourceConstructedTrueParameters.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts own phi base xs trees t fit execution inside).
Qed.
Theorem contexts:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  SourceNodeContextMotive.Node(em_cval middle)envC phi next root
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi next base xs)t.
Proof.
  intros phi base xs trees t fit execution inside.
  destruct(proj1(Forall_forall _ _)(SourceConstructedTrueContexts.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees fit execution)t inside)
    as[[reflection[closed satisfied]]rest].
  split;[exact closed|].
  rewrite <-(SourceContextValuation.true_value C M H(em_cval middle)envC ctx(Env_find envC)phi base xs),
    <-(NestedContextSyntax.variables ctx(Env_find envC)
      (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))).
  exact satisfied.
Qed.
Theorem frames:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  Forall(SourceFrame.Frame(hiAt next(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Proof.
  intros phi base xs trees t fit execution inside.
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as run.
  destruct(proj1(Forall_forall _ _)(SourceConstructedTrueContexts.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees fit execution)t inside)
    as[ready[bound known]].
  exact(SourceNodeAdmission.key_frames(passEnv q)mode ctx root fuel t run
    (AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))(conj bound known)).
Qed.
End Constructed.
End SourceConstructedNodeState.
Print Assumptions SourceConstructedNodeState.parameters.
Print Assumptions SourceConstructedNodeState.contexts.
