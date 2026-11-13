(** Every actual generated recursive call chooses one related callee
    before candidate quantification. The same executed caller visit and
    leaf prove landing for all admitted frames of the concrete node kit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor BlockRecCheck NestedPosDeriv CoreKnot BlockHoleFacts BlockCheckedFrames
  NestedConstructorConstruction NestedStoredDatum NestedPassFacts SourceSignedFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceReflectedNodeContexts
  SourceSignedContext StoredPresentationVisibility SourceNodeReadyMotive SourceForestReadiness
  SourceNodeContextMotive SourceNodeReadback SourceNodeValuation SourcePosTree SourceStackBindings
  SourceIndependentContextReflection SourcePassVisitForest SourceVariableBindings
  InstalledMinorConstructor OpenSyntaxFacts GeneratedPrefixClosed AcceptedBlockFrames SourceKnot
  SourceRecursorWitness HoleMono FlatTeleAcc StoredLfpDatum StoredContainerCoverage
  SourceConstructedTrueContexts SourceReflectedTrueParameters SourceConstructedNodeData SourceExecutedNodeRuns
  SourceNodeList SourceNodeParameterExtension LevelCompare SourceNodeRuns SourceFrame SourceNodeAdmission
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop SourceConstructedNodeTop
  SourceConstructedCallerClass SourceConstructedCallVisit SourceConstructedCallTargets SourceConstructedCandidateLanding SourceConstructedKitLands SourceConstructedNodeKit SourceConstructedClassKitData SourceConstructedClassPoint SourceClassPoint SourceCanonicalClasses NestedTelescopeLengths GeneratedCallData UnionRec NestedClause NestedNodeCalls SourceFieldRootVisits SourceConstructedCallerVisit SourceConstructedOutsideEntries SourceConstructedOwnEntries SourceConstructedClassCoordinates SourceConstructedOwnExecution SourceOwnClassRecords SourceNodeClassRecords SourceReturnedClassRows SourceReturnedOwnMetadata SourceConstructedRootCandidate SourceConstructedOutsideCandidate SourceConstructedNodeAdmission SourceDirectCallee
  SourceExecutedNodeScopes SourceNodeScopes NestedRootData NestedVisitRoots NestedVisitOrder StoredConstructorReading SourceNodeCoordinates
  SourceExecutedCallVisit SourceModelExtension SourceClaims ConstructorFieldDomains CtorReturn FieldInvariants
  SourceConstructedCallFacts SourceCallDirectTarget SourceReturnedClassCoverage CallLeafReadback NestedFieldLeaf
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallLanding.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck NestedPositivity.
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
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))(g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)(passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation allBlocks:=(SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentPresentations:=(StoredPresentationVisibility.presentations C M H envC(em_cval middle)
  (SourceSignedContext.recorded C M H _ _ _ currentSigned)).
Local Definition actual:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Proof. rewrite <-(SourceConstructedCallFacts.parameters C M H env old mode fuel decl raw q out result);exact facts. Defined.
Variables(phi:Name->nat)(base:nat->V)(xs:list V)(trees:list NestedPositivity.PosTree).
Hypothesis prefixFit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Hypothesis execution:SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees.
Hypothesis recorded:NestedPosRecords.NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees.
Local Abbreviation ns:=(SourcePosTree.forest trees).
Local Abbreviation par:=(SourceNodeParents.pointers trees).
Local Abbreviation datum:=(SourceNodeAdmissible.datum envC own allBlocks ns).
Local Abbreviation psi:=(SourceNodeAdmissible.levels envC ns phi).
Local Abbreviation frame:=(SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs).
Local Abbreviation component:=(SourceCallCandidateLanding.component C M H envC middle own currentPresentations ns(passShape q)recs).
Local Abbreviation point:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation Related:=(SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
  (map cv_type(passFormers q))ctx recs ns).
Local Abbreviation baseKit:=(SourceConstructedNodeKit.kit C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
  block recs g pre gens actual phi base xs trees prefixFit execution).
Theorem checked:forall c b,c<length recs->Related c b->forall t j fs,
  P.mem C t(NestedClause.indices(NestedRecursion.clause C M baseKit b)(component c b))->
  NestedClause.fits(NestedRecursion.clause C M baseKit b)(NestedRecursion.trueFrame C M baseKit b)
    (NestedRecursion.trueCarrier C M baseKit b)t(component c b)j fs->
  forall c' t' y,c'<length recs->
  P.mem C t'(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c')->
  P.mem C y(P.app C M(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c')t')->
  GeneratedCallData.Calls C M H(em_cval middle)envC phi point base(GeneratedCallData.data g(passReading q))xs c j fs
    (UnionRecursion.tagged C M c' t' y)->
  exists b',Related c' b' /\NestedNodeCalls.Lands C M baseKit b(component c b)t j fs b'(component c' b')t' y.
Proof.
  intros c b cb related t j fs index fitted c' t' y c'b index' element called.
  destruct(SourceConstructedClassCoordinates.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts trees c b execution cb related)
    as[bound[member[coordinate classMember]]].
  set(m:=SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c))).
  change(component c b=m)in coordinate.
  change(StoredLfpDatum.Fits C M H(datum b)(psi b)(frame b)(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))t(component c b)j fs)in fitted.
  rewrite coordinate in fitted.
  destruct(SourceConstructedCallerClass.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution recorded c b cb related j(proj1 fitted))
    as(prog & owner & cv & nf & us & ds & crest & kinds & fields & res & visits & depth & depthEq & selected & walk & inClass & direct & inForest & empty & owners & closed & uniform).
  subst depth.
  assert(initial:SourceNodeAdmissible.Adm C M H(em_cval middle)envC next own allBlocks ns phi base xs root par b
    (fun _ _ _ _=>True)(frame b)).
  { exact(SourceConstructedNodeTop.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
      block recs g pre gens actual phi base xs trees prefixFit execution b bound(fun _ _ _ _=>True)(fun _ _ _ _ _ _ _ _ _=>I)). }
  assert(typed:Tuples.InTupleSpace C M(StoredLfpDatum.level(datum b)(psi b))(StoredLfpDatum.width(datum b))
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))).
  { apply Tuples.lfpTuple_mem;exact H. }
  destruct(uniform(fun _ _ _ _=>True)(frame b)(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))initial typed t fs fitted)
    as[sigma[valuation[crestAt fieldFit]]].
  destruct(SourceConstructedCallVisit.extract C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution point
    owner _ prog sigma valuation c j cv nf us ds crest kinds fields res visits cb selected walk inClass
    ltac:(symmetry;exact(proj1(SourceConstructedCallFacts.shapes C M H env old mode fuel decl raw q out result)))crestAt fs fieldFit
    (SourceConstructedCallVisit.prefix_size C M H env old mode fuel decl raw q out result nested block recs g pre gens facts phi base xs prefixFit)
    (SourceConstructedCallVisit.prefix_bound C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit)c' t' y called)
    as(fvs & i & target & field & domains & leaf & vs & indices & sub & n & lv & prefix & args & fvarCount & fieldBound & calleeBound & targetAt & calleeMajor & ihParts & path & leafRoots & leafFrame & occurs & origin & named & syntax & restored & argumentFit & pointEq & valueEq & initialResult & allResults).
  destruct leafRoots as[leafKind[included directSub]].
  destruct syntax as[indexShape matcher].
  rewrite <-calleeMajor in named,indexShape,matcher.
  destruct(SourceConstructedCallTargets.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts trees execution phi base xs owner _ prog sigma valuation
    b c' leaf sub n lv prefix fvs i vs bound calleeBound leafKind occurs
    ltac:(intros node inside;exact(inForest node(directSub node inside)))
    ltac:(intros node inside;exact(direct node(directSub node inside)))empty owners origin named matcher)
    as[b'[related'[cases owners']]].
  destruct(SourceConstructedClassKitData.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution c' b' calleeBound related')
    as[calleeNodeBound[calleeMember[indicesEqual rest]]].
  pose proof(SourceConstructedClassPoint.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts ns c' b' calleeBound related' phi
    (SourceCallLeafReading.ruleValues C M H envC middle phi base xs(length(genPrefix g))fvs fs args indices))as pointEqual.
  assert(nodeIndex:P.mem C(SourceNodeAdmissible.point C M envC own allBlocks ns phi b'(component c' b')
    (SourceCallLeafReading.ruleValues C M H envC middle phi base xs(length(genPrefix g))fvs fs args indices))
    (StoredLfpDatum.indices C M H(datum b')(psi b')(frame b')(component c' b'))).
  { rewrite <-pointEqual,<-pointEq;rewrite indicesEqual in index';exact index'. }
  exists b';split;[exact related'|].
  rewrite pointEq,pointEqual,valueEq.
  apply(SourceConstructedKitLands.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
    block recs g pre gens actual phi base xs trees prefixFit execution b(component c b)t j fs c' b'
    (SourceCallLeafReading.ruleValues C M H envC middle phi base xs(length(genPrefix g))fvs fs args indices)
    (SpineModel.apps(nth i fs(P.pt C M))args)calleeMember).
  intros G rho admitted Y candidate fit.
  rewrite coordinate in fit.
  destruct(uniform G rho Y admitted candidate t fs fit)as[sigma'[accepted[typedCrest fieldFit']]].
  pose proof(allResults owner _ sigma' fs
    (proj1(SourceConstructedFullContext.valuation C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta ns phi base xs root owner _ prog sigma')accepted)typedCrest fieldFit')as reading.
  assert(fsCount:length fs=nf).
  { pose proof(ConstructorReturnReading.spineFit_length V ST(em_cval middle)envC phi _ _ _ fieldFit')as lengthFit.
    rewrite ConstructorFieldInvariants.readFields_length in lengthFit.
    pose proof(NestedTelescopeLengths.lengths _ _ _ _ _ walk)as lengths.
    change(length kinds=nf /\length fields=nf)in lengths;lia. }
  rewrite restored in argumentFit,reading,indexShape.
  rewrite indexShape in nodeIndex|-*.
  exact(SourceConstructedCandidateLanding.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
    block recs g pre gens actual phi base xs trees prefixFit execution b c' b' owner G Y prog sigma' leaf sub lv prefix i(length(genPrefix g))fvs fs domains
    cases owners' closed accepted ltac:(lia)ltac:(lia)(SourceFrame.wscoped_range _ _(proj1 leafFrame))calleeMember reading args argumentFit nodeIndex).
Qed.
End Constructed.
End SourceConstructedCallLanding.
Print Assumptions SourceConstructedCallLanding.checked.
