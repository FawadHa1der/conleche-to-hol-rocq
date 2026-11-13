(** Actual node candidates transfer to the true carrier using the old
    positivity derivation and reflected endpoint contexts. No semantic
    Full or Red premise is asserted for pinned replay operations. *)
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
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop SourceConstructedNodeAdmission SourceConstructedHoleRelation
  SourceConstructedNodeTransfer SourceNodeAncestorFrame SourceNodeCoordinates StoredLfpAccess Family FlatPosMono
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedTrueTransfer.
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
  let Adm:=SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks ns phi base xs root par in
  forall G,(forall b m t y,G b m t y->SourceNodeAdmissible.trueElement C M H(em_cval middle)envC next own allBlocks ns phi base xs b m t y)->
  forall b,b<S(length ns)->forall rho,Adm b G rho->forall Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level(datum b)(psi b))(StoredLfpDatum.width(datum b))
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y->
  Tuples.TupleLe C M(StoredLfpDatum.width(datum b))(StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y
    (StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))->
  forall idx c j fs,c<StoredLfpDatum.width(datum b)->StoredLfpDatum.Fits C M H(datum b)(psi b)rho Y idx c j fs->
    StoredLfpDatum.Fits C M H(datum b)(psi b)(frame b)(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))idx c j fs.
Proof.
  intros phi base xs trees prefixFit execution ns par datum psi frame Adm G valid[|i]limit rho admitted Y typed order idx c j fs component fitted.
  - change(rho=frame 0)in admitted;subst rho.
    pose proof(SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts prefixFit)as ownSat.
    pose proof(SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta)as recorded.
    destruct(StoredLfpDatum.fit_accessible C M H own(em_cval middle)
      (StoredContainerCoverage.clauses C M H(em_cval middle)currentPresentations own recorded)phi _ ownSat)
      as[bound[graded accessible]].
    exact(StoredLfpAccess.fits_monotone C M H own phi _ bound accessible Y _ typed(Tuples.lfpTuple_mem C M H _ _ _ _)order c component idx j fs fitted).
  - set(t:=nth i ns SourcePosTree.defaultTree).
    assert(listed:In t ns)by(apply nth_In;lia).
    assert(entry:SourceNodeOwners.entry ns(S i)=t)by(apply SourceNodeCoordinates.entry_successor).
    destruct admitted as[sigma[accepted keyframe]];fold t in accepted,keyframe;subst rho.
    set(prog:=SourcePosTree.ancestor t).
    set(d:=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t))).
    set(u:=UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))).
    set(actual:=SourceNodeList.nodeFrame C M H(em_cval middle)envC next phi base xs t).
    set(trueVal:=SourceNodeValuation.trueVal C M H(em_cval middle)envC phi next base xs prog).
    set(Val:=SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root
      (SourceNodeOwners.owner ns par(S i))G prog).
    set(R:=fun a b=>Val a/\b=trueVal).
    set(params:=fun a=>SourceNodeAdmissible.keyFrame C M H(em_cval middle)envC next phi base prog a(keyArgs(SourcePosTree.key t))).
    change(Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u actual)Y)in typed.
    change(Tuples.TupleLe C M(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u actual)Y(StoredLfpDatum.carrier C M H d u actual))in order.
    change(c<StoredLfpDatum.width d)in component.
    change(StoredLfpDatum.Fits C M H d u(params sigma)Y idx c j fs)in fitted.
    change(StoredLfpDatum.Fits C M H d u actual(StoredLfpDatum.carrier C M H d u actual)idx c j fs).
    pose proof(SourceSignedContext.widths C M H _ _ _ currentSigned d
      (SourceNodeList.selected_recorded V own allBlocks envC _
        (SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
          shape verified TupleExt OccChoice TreeMeta)))as width.
    pose proof(proj1(Forall_forall _ _)(SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)t listed)as run.
    pose proof(SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t prefixFit execution listed)as frames.
    pose proof(proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts prefixFit))as count.
    assert(actual_params:params trueVal=actual).
    { symmetry;exact(SourceNodeAncestorFrame.reading C M H TupleExt(em_cval middle)envC next phi base xs t count(proj1(proj2(proj2 run)))frames). }
    assert(equal:forall rho,Val rho->forall m,m<StoredLfpDatum.width d->
      StoredLfpDatum.indices C M H d u(params rho)m=StoredLfpDatum.indices C M H d u actual m).
    { intros rho valuation;exact(proj2(SourceConstructedNodeAdmission.positive C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
        phi base xs trees t(SourceNodeOwners.owner ns par(S i))G rho prefixFit execution listed valuation)). }
    assert(candidates:forall a b,R a b->
      Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u(params a))Y /\
      Tuples.InTupleSpace C M(StoredLfpDatum.level d u)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d u(params b))
        (StoredLfpDatum.carrier C M H d u actual)).
    { intros a b[valuation ->];rewrite actual_params;split;[|apply(Tuples.lfpTuple_mem C M H)].
      intros m bound;rewrite(equal a valuation m bound);exact(typed m bound). }
    assert(compared:forall a b,R a b->forall m,m<StoredLfpDatum.members d->
      Families.FamLe C M(StoredLfpDatum.indices C M H d u(params a)m)(Y m)(StoredLfpDatum.carrier C M H d u actual m)).
    { intros a b[valuation ->]m bound;rewrite(equal a valuation m ltac:(rewrite width;exact bound)).
      exact(order m ltac:(rewrite width;exact bound)). }
    destruct(SourceConstructedHoleRelation.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
      phi base xs trees prefixFit execution G valid(S i)ltac:(lia)ltac:(fold ns;lia)(SourceNodeOwners.owner ns par(S i)))as[holeframe satisfied].
    fold ns in holeframe,satisfied;rewrite entry in holeframe,satisfied;fold prog R in holeframe,satisfied.
    pose proof(SourceConstructedNodeTransfer.checked C M H TupleExt TreeMeta env old prior mode fuel decl raw q out result verified
      own phi trees t execution listed R)as transfer.
    rewrite <-(SourceConstructedFullContext.selection C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta)in transfer;fold d u in transfer.
    pose proof(SourceStackBindings.depth ctx root prog(AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)))as depth.
    fold prog in transfer;rewrite depth in transfer.
    specialize(transfer holeframe satisfied(fun _=>base)(fun _ _=>Y)(fun _ _=>StoredLfpDatum.carrier C M H d u actual)).
    specialize(transfer candidates compared sigma trueVal(conj accepted eq_refl)c ltac:(rewrite <-width;exact component)idx j fs fitted).
    change(StoredLfpDatum.Fits C M H d u(params trueVal)(StoredLfpDatum.carrier C M H d u actual)idx c j fs)in transfer.
    rewrite actual_params in transfer;exact transfer.
Qed.
End Constructed.
End SourceConstructedTrueTransfer.
Print Assumptions SourceConstructedTrueTransfer.checked.
