(** Actual own and outside constructor fits at the full carrier have
    retained field readings at the computed trueVal. The same accepted
    pass supplies all visits and constructor metadata. *)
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
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
From ConLeche Require Import NestedPosDeriv SourceStoredCarrierValuation SourceConstructedNodeState SourceRootMemberHole
  SourceConstructedOwnParameters StoredGroupValues SourceRootValuation SourceConstructedRootAdmission NestedStoredHoleContext SourceFoundation SourceStoredFoundation.
From ConLeche Require Import SourceConstructedCarrierValuation SourceConstructedRootCandidate SourceConstructedOutsideRoots
  NestedRootData NestedVisitRoots NestedVisitOrder NestedPosRecords SourceFramedReading Tuple SourceNodeAncestorFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedFullVisit.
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
Theorem root_visit:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  forall m,m<StoredLfpDatum.members own->forall j,j<StoredLfpDatum.constructorCount own m->forall index fs,
  StoredLfpDatum.Fits C M H own phi(SourceRootValuation.parameters ctx base xs)
    (StoredLfpDatum.carrier C M H own phi(SourceRootValuation.parameters ctx base xs))index m j fs->
  exists d visits,
    nth_error(nth m(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result)[])j=Some d /\
    NestedRootData.Checked(CoreKnot.opsAt mode fuel)(passEnv q)ctx holes d /\
    PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx(tele[](hiAt ctx 0)(NestedRootData.arity d)0
      (NestedRootData.crest d)(NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
    NestedVisitRoots.Included visits trees /\NestedVisitOrder.Included visits trees /\
    In(NestedRootData.record ctx d)(passTable q) /\
    SourceFramedReading.At(passEnv q)first phi(SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs[])
      (hiAt ctx 0)(NestedRootData.crest d) /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi(SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs[])
      (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))fs.
Proof.
  intros phi base xs trees prefixFit execution m member j ctorBound index fs fitted.
  destruct(SourceConstructedRootCandidate.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts
    phi base xs trees prefixFit execution m member j ctorBound)
    as[d[visits[selected[checked[walk[direct[included[inTable semantic]]]]]]]].
  assert(typed:Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
    (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))
    (StoredLfpDatum.carrier C M H own phi(SourceRootValuation.parameters ctx base xs)))by(exact(Tuples.lfpTuple_mem C M H _ _ _ _)).
  destruct(semantic(fun _ _ _ _=>True)(SourceRootValuation.parameters ctx base xs)_ eq_refl typed index fs fitted)
    as[crestAt[fieldFit admitted]].
  pose proof(SourceConstructedCarrierValuation.root_value C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs prefixFit)as equal.
  rewrite equal in crestAt,fieldFit.
  exists d,visits;split;[exact selected|split;[exact checked|split;[exact walk|split;[exact direct|split;[exact included|split;[exact inTable|]]]]]].
  exact(conj crestAt fieldFit).
Qed.
Theorem node_visit:forall phi base xs trees t,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees->In t(SourcePosTree.forest trees)->
  let d:=SourceNodeList.selected own allBlocks envC(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let params:=SourceNodeList.nodeFrame C M H(em_cval middle)envC ctx phi base xs t in
  let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in let ds:=keyArgs(SourcePosTree.key t)in
  let grp:=SourcePosTree.group t in let dep:=hiAt ctx(length prog)in
  let target:=SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs(rev(grpNews us ds dep grp)++prog)in
  forall m,m<StoredLfpDatum.members d->forall j,j<StoredLfpDatum.constructorCount d m->forall index fs,
  StoredLfpDatum.Fits C M H d psi params(StoredLfpDatum.carrier C M H d psi params)index m j fs->
  exists cv nf crest kinds fields res visits,
    StoredConstructorReading.StoredConstructorReading.Entry C M H d(passEnv q)m j cv(length ds)nf /\
    nestCrest(map fst grp)us ds(grpHoles dep grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx(tele(rev(grpNews us ds dep grp)++prog)(dep+length grp)nf 0 crest kinds fields res)visits /\
    NestedVisitRoots.Included visits(SourcePosTree.children t) /\NestedVisitOrder.Included visits(SourcePosTree.children t) /\
    In(nestCtorNf ctx(rev(grpNews us ds dep grp)++prog)(dep+length grp)us ds cv fields res)(passTable q) /\
    length fields=nf /\length kinds=nf /\
    SourceFramedReading.At(passEnv q)first phi target(dep+length grp)crest /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi target(FlatTelescopeAccessibility.readFields(dep+length grp)fields)fs.
Proof.
  intros phi base xs trees t prefixFit execution recorded inside d psi params prog us ds grp dep target m member j ctorBound index fs fitted.
  pose proof(SourceConstructedOutsideRoots.checked C M H env old prior mode fuel decl raw q out result verified own phi trees t
    execution recorded inside)as outside.
  rewrite <-(SourceConstructedFullContext.selection C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta)in outside.
  destruct(outside m member j ctorBound)as[cv[nf[crest[kinds[fields[res[visits[entry[crestRun[walk[direct[included[inTable[fieldCount[kindCount semantic]]]]]]]]]]]]]]].
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as running.
  pose proof(SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t prefixFit execution inside)as frames.
  pose proof(proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts prefixFit))as count.
  assert(frame:params=HoleMonotonicity.consList(NestedSubstitutionReading.NestedSubstitutionReading.readValues(em_cval middle)envC phi dep
    (SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs prog)ds)base).
  { exact(SourceNodeAncestorFrame.reading C M H TupleExt(em_cval middle)envC ctx phi base xs t count(proj1(proj2(proj2 running)))frames). }
  assert(typed:Tuples.InTupleSpace C M(StoredLfpDatum.level d psi)(StoredLfpDatum.width d)(StoredLfpDatum.indices C M H d psi params)
    (StoredLfpDatum.carrier C M H d psi params))by(exact(Tuples.lfpTuple_mem C M H _ _ _ _)).
  pose proof(SourceConstructedTrueContexts.node C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t prefixFit execution inside)as satisfied.
  specialize(semantic(SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs prog)base
    (StoredLfpDatum.carrier C M H d psi params)satisfied).
  cbv zeta in semantic;fold prog us ds grp dep d psi in semantic.
  unfold ST in frame,semantic.
  rewrite <-frame in semantic.
  destruct(semantic typed index fs fitted)as[crestAt[fieldFit groupSat]].
  pose proof(SourceConstructedCarrierValuation.node C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t prefixFit execution inside)as equal.
  fold d psi params prog us ds grp dep in equal.
  pose proof(eq_ind _ (fun sigma=>SourceFramedReading.At(passEnv q)first phi sigma(dep+length grp)crest)crestAt _ equal)as crestAt'.
  pose proof(eq_ind _ (fun sigma=>HoleMonotonicity.SpineFit(em_cval middle)envC phi sigma
    (FlatTelescopeAccessibility.readFields(dep+length grp)fields)fs)fieldFit _ equal)as fieldFit'.
  exists cv,nf,crest,kinds,fields,res,visits.
  split;[exact entry|split;[exact crestRun|split;[exact walk|split;[exact direct|split;[exact included|split;[exact inTable|split;[exact fieldCount|split;[exact kindCount|]]]]]]]].
  exact(conj crestAt' fieldFit').
Qed.
End Constructed.
End SourceConstructedFullVisit.
Print Assumptions SourceConstructedFullVisit.node_visit.
