(** One fixed executed outside-constructor visit retains direct child
    roots. Every admitted candidate has an old-model crest reading,
    current retained field fit, and the full extended addOwn valuation. *)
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
  SourceConstructedNodeState SourceConstructedChildAdmission SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeCoordinates SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedOutsideRoots SourceCanonicalNodeGroup StoredContainerGroup SourceFramedReading
  NestedPosDeriv NestedPosRecords NestedVisitOrder NestedVisitRoots StoredConstructorReading
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOutsideCandidate.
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
Theorem checked:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees->
  let ns:=SourcePosTree.forest trees in let par:=SourceNodeParents.pointers trees in
  forall b,0<b->b<=length ns->
  let t:=SourceNodeOwners.entry ns b in let prog:=SourcePosTree.ancestor t in
  let us:=keyLevels(SourcePosTree.key t)in let ds:=keyArgs(SourcePosTree.key t)in
  let grp:=SourcePosTree.group t in let dep:=hiAt ctx(length prog)in
  let d:=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))us in
  forall c,c<StoredLfpDatum.members d->forall j,j<StoredLfpDatum.constructorCount d c->
  exists cv nf crest kinds fields res visits,
    StoredConstructorReading.Entry C M H d(passEnv q)c j cv(length ds)nf /\
    nestCrest(map fst grp)us ds(grpHoles dep grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    NestedPositivity.PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx
      (NestedPositivity.tele(rev(grpNews us ds dep grp)++prog)(dep+length grp)nf 0 crest kinds fields res)visits /\
    NestedVisitRoots.Included visits(SourcePosTree.children t) /\
    NestedVisitOrder.Included visits(SourcePosTree.children t) /\
    In(nestCtorNf ctx(rev(grpNews us ds dep grp)++prog)(dep+length grp)us ds cv fields res)(passTable q) /\
    length fields=nf /\length kinds=nf /\
  forall G sigma Y,
    SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root
      (SourceNodeOwners.owner ns par b)G prog sigma->
    let params:=SourceNodeAdmissible.keyFrame C M H(em_cval middle)envC next phi base prog sigma ds in
    let vals:=StoredGroupValues.values C M H d psi grp params Y in
    let target:=HoleMonotonicity.consList vals sigma in
    let actual:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs b in
    let bigger:=NestedRecursion.addOwn C M G b(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d psi actual)Y in
    Tuples.InTupleSpace C M(StoredLfpDatum.level d psi)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d psi params)Y->
    forall idx fs,StoredLfpDatum.Fits C M H d psi params Y idx c j fs->
    SourceFramedReading.At(passEnv q)first phi target(dep+length grp)crest /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi target(FlatTelescopeAccessibility.readFields(dep+length grp)fields)fs /\
    SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root
      (fun i=>if i<?length prog then SourceNodeOwners.owner ns par b i else b)bigger
      (rev(grpNews us ds dep grp)++prog)target.
Proof.
  intros phi base xs trees prefixFit execution recorded ns par b positive bounded t prog us ds grp dep d psi c member j ctorBound.
  assert(listed:In t ns)by(apply SourceNodeOwners.entry_in;assumption).
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t listed)as run.
  pose proof(SourceConstructedOutsideRoots.checked C M H env old prior mode fuel decl raw q out result verified
    own phi trees t execution recorded listed)as visits.
  rewrite <-(SourceConstructedFullContext.selection C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta)in visits.
  destruct(visits c member j ctorBound)as[cv[nf[crest[kinds[fields[res[walked[entry[crestRun[walk[rootInside[included[inTable[fieldCount[kindCount semantic]]]]]]]]]]]]]]].
  exists cv,nf,crest,kinds,fields,res,walked.
  split;[exact entry|split;[exact crestRun|split;[exact walk|split;[exact rootInside|split;[exact included|split;[exact inTable|split;[exact fieldCount|split;[exact kindCount|]]]]]]]].
  intros G sigma Y admitted params vals target actual bigger typed idx fs fitted.
  pose proof(proj1(SourceConstructedFullContext.valuation C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta ns phi base xs root(SourceNodeOwners.owner ns par b)G prog sigma)admitted)as oldVal.
  pose proof(SourceNodeAdmissible.satisfied C M H _ _ _ _ _ _ _ _ _ _ _ _ _ _ oldVal)as sat.
  destruct(semantic sigma base Y sat typed idx fs fitted)as[crestAt[fieldFit groupSat]].
  split;[exact crestAt|split;[exact fieldFit|]].
  assert(groupScope:Sat(em_cval middle)envC phi
    (SourceVariableBindings.ContextOf(SourceStackBindings.vars next root(rev(grpNews us ds dep grp)++prog)))target).
  { rewrite <-(NestedContextSyntax.variables ctx(Env_find envC)
      (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))).
    destruct(SourceCanonicalNodeGroup.selected C M H(passEnv q)ctx(em_cval first)own presentations
      (SourceSignedContext.coverage C M H _ _ _ signed)_ t run)as[selected[isStored group]].
    pose proof(SourceStackBindings.frame ctx root prog us ds grp(StoredContainerGroup.instantiated _ _ _ _ _ _ group))as stackEqual.
    rewrite (AcceptedBlockFrames.depth _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)) in stackEqual.
    replace (hiAt ctx 0 + length prog) with (hiAt ctx(length prog)) in stackEqual by (unfold hiAt;lia).
    exact(eq_ind _ (fun vars=>Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf vars)target) groupSat _ (eq_sym stackEqual)). }
  pose proof(SourceConstructedChildAdmission.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
    phi base xs trees prefixFit execution b G sigma Y
    (fun i=>if i<?length prog then SourceNodeOwners.owner ns par b i else b))as child.
  cbv zeta in child.
  unfold SourceNodeAdmissible.datum,SourceNodeAdmissible.levels in child.
  fold ns par in child.
  rewrite(SourceNodeCoordinates.datum V own allBlocks envC ns b positive),
    (SourceNodeCoordinates.levels envC ns phi b positive)in child.
  exact(child positive bounded admitted typed groupScope(fun _=>eq_refl)).
Qed.
End Constructed.
End SourceConstructedOutsideCandidate.
Print Assumptions SourceConstructedOutsideCandidate.checked.
