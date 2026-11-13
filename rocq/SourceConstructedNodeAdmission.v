(** Actual prefix fit and the same executed forest derive parameter
    satisfaction and all-width index agreement for every admitted node. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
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
  SourceRootValuation SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeIndexAgreement SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeCoordinates SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedNodeAdmission.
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
Theorem positive:forall phi base xs trees t owner G sigma,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks(SourcePosTree.forest trees)phi base xs root
    owner G(SourcePosTree.ancestor t)sigma->
  let d:=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let params:=SourceNodeAdmissible.keyFrame C M H(em_cval middle)envC next phi base(SourcePosTree.ancestor t)sigma(keyArgs(SourcePosTree.key t))in
  StoredLfpDatum.ParameterSat C M H d psi params /\
  forall m,m<StoredLfpDatum.width d->StoredLfpDatum.indices C M H d psi params m=
    StoredLfpDatum.indices C M H d psi(SourceNodeList.nodeFrame C M H(em_cval middle)envC next phi base xs t)m.
Proof.
  intros phi base xs trees t owner G sigma fit execution inside admitted d psi params.
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as run.
  destruct(proj1(Forall_forall _ _)(SourceConstructedTrueContexts.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees fit execution)t inside)
    as[[reflected[closed satisfied]][bound known]].
  pose proof(proj1(SourceConstructedFullContext.valuation C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta(SourcePosTree.forest trees)phi base xs root owner G _ sigma)admitted)as oldVal.
  pose proof(SourceNodeAdmissible.satisfied C M H _ _ _ _ _ _ _ _ _ _ _ _ _ _ oldVal)as oldSat.
  pose proof(SourceNodeAdmissible.agree C M H _ _ _ _ _ _ _ _ _ _ _ _ _ _ admitted)as agreement.
  assert(depth:length(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t))=hiAt ctx(length(SourcePosTree.ancestor t))).
  { apply SourceStackBindings.depth;exact(AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)). }
  split.
  - unfold d,psi;rewrite(SourceConstructedFullContext.selection C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta),
      <-(SourceConstructedNodeData.selection C M H env old prior mode fuel decl raw q out result own _),
      <-(SourceConstructedNodeData.levels C M H env old prior mode fuel decl raw q out result own t run).
    pose proof(proj1(SourceNodeParameterExtension.checked C M H(passEnv q)first envC(em_cval middle)phi mode ctx own
      (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
      presentations(SourceSignedContext.coverage C M H _ _ _ signed)(SourceSignedContext.signatures C M H _ _ _ signed)
      (SourceSignedContext.syntax C M H _ _ _ signed)(SourceSignedContext.readings C M H _ _ _ signed)
      ltac:(intros f;exact(SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
      ltac:(intros f;exact(SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
      ltac:(intros f;exact(SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
      fuel t(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t))sigma base run depth bound known reflected oldSat))as parameterSat.
    rewrite depth in parameterSat;exact parameterSat.
  - exact(SourceNodeIndexAgreement.all_width C M H TupleExt envC next(em_cval middle)own currentPresentations
      (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.syntax C M H _ _ _ currentSigned)
      (SourceSignedContext.readings C M H _ _ _ currentSigned)
      (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))t phi base xs sigma
      (proj1(Forall_forall _ _)(SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)t inside)
      (proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit))
      (SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
      agreement(SourceSignedContext.widths C M H _ _ _ currentSigned d
        (SourceNodeList.selected_recorded V own allBlocks envC _
          (SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
            shape verified TupleExt OccChoice TreeMeta)))).
Qed.
Theorem checked:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  let ns:=SourcePosTree.forest trees in let par:=SourceNodeParents.pointers trees in
  forall b,b<S(length ns)->forall G rho,
  SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks ns phi base xs root par b G rho->
  let d:=SourceNodeAdmissible.datum envC own allBlocks ns b in
  let psi:=SourceNodeAdmissible.levels envC ns phi b in
  let actual:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs b in
  StoredLfpDatum.ParameterSat C M H d psi rho /\forall m,m<StoredLfpDatum.width d->
    StoredLfpDatum.indices C M H d psi rho m=StoredLfpDatum.indices C M H d psi actual m.
Proof.
  intros phi base xs trees fit execution ns par[|i]limit G rho admitted d psi actual.
  - change(rho=SourceRootValuation.parameters next base xs)in admitted;subst rho;split;[|reflexivity].
    exact(SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit).
  - destruct admitted as[sigma[accepted ->]].
    exact(positive phi base xs trees(nth i ns SourcePosTree.defaultTree)_ G sigma fit execution
      ltac:(fold ns;apply nth_In;lia)accepted).
Qed.
End Constructed.
End SourceConstructedNodeAdmission.
Print Assumptions SourceConstructedNodeAdmission.checked.
