(** One own constructor and its actual direct-root visits are selected
    before candidate valuations. Every fitted candidate reuses this datum
    for old crest reading, current fields, and full root addOwn admission. *)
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
  SourceRootValuation SourceFoundation SourceStoredFoundation
  NestedRootData NestedRootVisitRoots SourceNestedBlockAccessibility NestedStoredFieldReading SourceConstructedRootVisit SourceConstructedRootAdmission SourceConstructedOwnParameters
  NestedPosDeriv NestedPosRecords NestedVisitOrder NestedVisitRoots StoredConstructorReading
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRootCandidate.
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
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q out result).
Theorem checked:forall phi base xs trees,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  forall m,m<StoredLfpDatum.members own->forall j,j<StoredLfpDatum.constructorCount own m->
  exists d visits,
    nth_error(nth m data[])j=Some d /\
    NestedRootData.Checked(CoreKnot.opsAt mode fuel)(passEnv q)ctx holes d /\
    PosD(CoreKnot.opsAt mode fuel)(passEnv q)ctx(tele[](hiAt ctx 0)(NestedRootData.arity d)0
      (NestedRootData.crest d)(NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
    NestedVisitRoots.Included visits trees /\NestedVisitOrder.Included visits trees /\
    In(NestedRootData.record ctx d)(passTable q) /\
    forall G rho Y,
    SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks(SourcePosTree.forest trees)phi base xs root
      (SourceNodeParents.pointers trees)0 G rho->
    Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
      (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))Y->
    forall idx fs,StoredLfpDatum.Fits C M H own phi rho Y idx m j fs->
    let target:=StoredLfpDatum.frame C M H own phi rho Y in
    SourceFramedReading.At(passEnv q)first phi target(hiAt ctx 0)(NestedRootData.crest d) /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi target
      (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))fs /\
    SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks(SourcePosTree.forest trees)phi base xs root
      (SourceNodeOwners.owner(SourcePosTree.forest trees)(SourceNodeParents.pointers trees)0)
      (NestedRecursion.addOwn C M G 0(StoredLfpDatum.width own)
        (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))Y)[]target.
Proof.
  intros phi base xs trees prefixFit execution m member j ctorBound.
  assert(bound:j<length(nth m data[])).
  { change(j<length(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[])m))in ctorBound.
    unfold SourceNestedBlockAccessibility.fields in ctorBound;rewrite length_map in ctorBound;exact ctorBound. }
  set(d:=nth j(nth m data[])NestedRootData.default).
  assert(selected:nth_error(nth m data[])j=Some d)by(apply nth_error_nth';exact bound).
  assert(inside:In d(nth m data[]))by(exact(nth_error_In _ _ selected)).
  pose proof(NestedStoredFieldReading.checked C M H env old mode fuel sourceNp decl raw q out result shape m member d inside)as checked.
  destruct execution as[roots[seeds[forest[executed seedRuns]]]].
  destruct(NestedRootVisitRoots.selected _ _ _ _ _ _ _(NestedPassFacts.alignment _ _ _ _ _ _ _ source)executed m d inside)
    as[visits[walk direct]].
  assert(included:NestedVisitRoots.Included visits trees).
  { intros t it;rewrite forest;apply in_or_app;left;exact(direct t it). }
  assert(recorded:In(NestedRootData.record ctx d)(passTable q)).
  { pose proof(NestedPassFacts.recorded _ _ _ _ _ _ _ source)as records.
    destruct(nth_error data m)as[row|]eqn:atRow.
    - rewrite(nth_error_nth _ _ [] atRow)in inside.
      exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)records row(nth_error_In _ _ atRow))d inside).
    - apply nth_error_None in atRow;rewrite nth_overflow in inside by exact atRow;contradiction. }
  exists d,visits;split;[exact selected|split;[exact checked|split;[exact walk|split;[exact included|split;[apply NestedVisitRoots.forest;exact included|split;[exact recorded|]]]]]].
  intros G rho Y admitted typed idx fs fit target.
  change(rho=SourceRootValuation.parameters ctx base xs)in admitted.
  pose proof(SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts prefixFit)as params.
  assert(satisfied:StoredLfpDatum.ParameterSat C M H own phi rho)by(rewrite admitted;exact params).
  assert(candidate:Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)(StoredLfpDatum.indices C M H own phi rho)Y)
    by(rewrite admitted;exact typed).
  destruct(SourceConstructedRootVisit.checked C M H TupleExt env old mode fuel sourceNp decl raw q out result shape
    (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old
      (SourceSignedFoundation.stored C M H env old prior)))verified phi rho Y idx m j fs satisfied candidate member fit)
    as[d'[ignored[atD[checkD[walkD[inTable[crestAt fieldFit]]]]]]].
  rewrite selected in atD;inversion atD;subst d'.
  split;[exact crestAt|split;[exact fieldFit|]].
  unfold target;rewrite admitted.
  exact(SourceConstructedRootAdmission.reindexed C M H TupleExt OccChoice TreeMeta env old prior mode fuel sourceNp decl raw q out result
    shape verified allBlocks(SourcePosTree.forest trees)phi base xs _ G Y
    (proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts prefixFit))params typed).
Qed.
End Constructed.
End SourceConstructedRootCandidate.
Print Assumptions SourceConstructedRootCandidate.checked.
