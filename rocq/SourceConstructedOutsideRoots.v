(** Actual outside candidate fits yield their exact old-checker visits
    and installed-model retained fields. Context reflection, node family
    selection and all checker services are derived from the same accepted
    constructor Result and prior signed foundation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerLookupFacts AcceptedBlockFrames LevelCompare SourceFrame
  NestedConstructorConstruction NestedPassFacts NestedContextReindex SourceConstructorContext
  SourceConstructedContextReflection SourceSignedFoundation SourceSignedContext StoredPresentationVisibility StoredContainerCoverage
  StoredLfpDatum StoredFamilySelection SourceInductiveNodeSelection SourceCanonicalNodeGroup SourcePosTree SourceNodeRuns SourceNodeList
  SourceConstructedNodeData SourceConstructedForestReflection SourceExecutedNodeRuns SourcePassVisitForest SourceReflectedNodeVisitRoots
  NestedPosDeriv NestedPosRecords NestedNodeRecords NestedVisitOrder NestedVisitRoots StoredConstructorReading SourceFramedReading
  SourceNodeReadyMotive SourceNodeAdmission SourceStackBindings SourceKnot SourceServices SourceVariableBindings
  StoredGroupValues NestedSubstitutionReading HoleMono FlatTeleAcc Tuple Access.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOutsideRoots.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Hypothesis verified:verifiedChecks mode=true.
Theorem checked:forall own phi trees t,
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees->
  In t(SourcePosTree.forest trees)->
  let datum:=SourceNodeList.selected own blocks envC(keyName(SourcePosTree.key t))in
  let psi:=LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in
  let ds:=keyArgs(SourcePosTree.key t)in let grp:=SourcePosTree.group t in let dep:=hiAt ctx(length prog)in
  forall c,c<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum c->
  exists cv nf crest kinds fields res visits,
    StoredConstructorReading.Entry C M H datum(passEnv q)c j cv(length ds)nf /\
    nestCrest(map fst grp)us ds(grpHoles dep grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx(tele(rev(grpNews us ds dep grp)++prog)(dep+length grp)nf 0 crest kinds fields res)visits /\
    NestedVisitRoots.Included visits(SourcePosTree.children t) /\
    NestedVisitOrder.Included visits(SourcePosTree.children t) /\
    In(nestCtorNf ctx(rev(grpNews us ds dep grp)++prog)(dep+length grp)us ds cv fields res)(passTable q) /\
    length fields=nf /\length kinds=nf /\
  forall sigma base Y,
  Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t)))sigma->
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues(em_cval middle)envC phi dep sigma ds)base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params Y)sigma in
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params)Y->
  forall idx xs,StoredLfpDatum.Fits C M H datum psi params Y idx c j xs->
    SourceFramedReading.At(passEnv q)first phi target(dep+length grp)crest /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi target(FlatTelescopeAccessibility.readFields(dep+length grp)fields)xs /\
    Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog++grpHoles dep grp))target.
Proof.
  intros own phi trees t execution records inside datum psi prog us ds grp dep c member j ctor_bound.
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as run.
  pose proof(proj1(Forall_forall _ _)(SourceConstructedForestReflection.checked C M H env old prior mode fuel decl raw q out result verified phi trees execution)t inside)
    as[reflected[bound known]].
  set(vars:=SourceStackBindings.vars ctx root prog)in *.
  assert(depth:length root=hiAt ctx 0).
  { exact(AcceptedBlockFrames.depth _ _ _ _ _
      (NestedPassFacts.context _ _ _ _ _ _ _(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result))). }
  assert(size:length vars=dep)by(apply SourceStackBindings.depth;exact depth).
  assert(frames:Forall(SourceFrame.Frame(length vars))ds).
  { rewrite size;exact(SourceNodeAdmission.key_frames(passEnv q)mode ctx root fuel t run depth(conj bound known)). }
  assert(data_equal:datum=SourceNodeList.selected own blocks(passEnv q)(keyName(SourcePosTree.key t))).
  { symmetry;exact(SourceConstructedNodeData.selection C M H env old prior mode fuel decl raw q out result own _). }
  assert(level_equal:psi=LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams(passEnv q)(keyName(SourcePosTree.key t)))us).
  { unfold psi;rewrite <-(SourceConstructedNodeData.levels C M H env old prior mode fuel decl raw q out result own t run);reflexivity. }
  rewrite data_equal,level_equal in *.
  pose proof(SourceReflectedNodeVisitRoots.checked C M H(passEnv q)first envC(em_cval middle)phi mode ctx own
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
    presentations(SourceSignedContext.coverage C M H _ _ _ signed)(SourceSignedContext.signatures C M H _ _ _ signed)
    (SourceSignedContext.syntax C M H _ _ _ signed)(SourceSignedContext.readings C M H _ _ _ signed)
    ltac:(intros f;exact(SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceServices.sort(passEnv q)first(CoreKnot.pureKnot mode f)(fun psi=>NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result psi mode f verified)phi))
    ltac:(intros f;exact(SourceKnot.whnf_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    fuel t vars(passTable q)run size bound frames known reflected
    (NestedNodeRecords.tree _ _ _ _ _ records t inside)c member j ctor_bound)as visited.
  rewrite size in visited;exact visited.
Qed.
End Constructed.
End SourceConstructedOutsideRoots.
Print Assumptions SourceConstructedOutsideRoots.checked.
