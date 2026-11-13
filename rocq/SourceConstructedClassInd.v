(** Induction for the actual returned recursor classes at the actual
    generated calls. The node kit has its constructed call predecessors;
    coverage, compatibility, constructor bounds and uniform landing are
    all derived from one executed and recorded source forest. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredHoleContext
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceConstructorContext
  SourceConstructedContextReflection SourceConstructedPrefixContext SourceConstructedFullContext
  SourceConstructedNodeData SourceReflectedClassParameters SourcePassContextParameters
  SourceReturnedClassCoverage SourceRootParameterContext SourceRootValuation SourceNodeContextMotive SourceStackBindings
  SourceSignedContext StoredPresentationVisibility StoredContainerCoverage StoredLfpDatum StoredFamilySelection
  SourceNodeList SourceCanonicalClasses SourceTargetClasses SourceVariableBindings SourceOpenBindings
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator GeneratedPrefixClosed CtorReturn FieldInvariants SourceNodeValuation SourceConstructedClassContext SourceConstructedClassParameters SourceConstructedFormerSignatures
  SourceMatchedParameterClassData SourceMatchedNodeMetadata StoredFormerSyntax SourceConstructedNodeState SourcePassVisitForest
  SourceNodeAdmissible SourceNodeOwners SourceNodeCoordinates SourceNodeMatchReindex SourceNodeRuns NestedContextReindex NestedPosReindex
  SourceExecutedNodeScopes SourceNodeScopes NestedPosDeriv SourceConstructedOutsideClassData
  SourceConstructedOwnClass SourceConstructedOwnParameters FittedSpine SourceReturnedOwnMetadata
  SourceCallCandidateLanding StoredGroupCoordinates NestedStageReadings SourceConstructedClassCoordinates
  SourceConstructedClassData SourceConstructedNodeKit NestedClause NestedRec SourceConstructedClassKitData
  SourceConstructedClassConstructorBound SourceConstructedCallLanding SourceExecutedClassCoverage
  SourceClassPoint GeneratedCallData NestedPresentedInd NestedClassInd NestedNodeCalls NestedNodeInd UnionRec NestedPosRecords.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassInd.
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
Local Abbreviation source:=(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Abbreviation allBlocks:=(SourceConstructedFullContext.allBlocks C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation currentPresentations:=(StoredPresentationVisibility.presentations C M H envC(em_cval middle)
  (SourceSignedContext.recorded C M H _ _ _ currentSigned)).
Local Definition contextual:SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC(passShape q)nested(ctxParams ctx)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Proof.
  rewrite <-(SourcePassContextParameters.checked _ _ _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)
    (NestedPassFacts.context _ _ _ _ _ _ _ source));exact facts.
Defined.
Variables(phi:Name->nat)(base:nat->V)(xs:list V)(trees:list NestedPositivity.PosTree).
Hypothesis prefixFit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Hypothesis execution:SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees.
Hypothesis recorded:NestedPosRecords.NestedPosRecords.TreeRec(CoreKnot.opsAt mode fuel)(passEnv q)ctx(passTable q)trees.
Local Abbreviation ns:=(SourcePosTree.SourcePosTree.forest trees).
Local Abbreviation baseKit:=(SourceConstructedNodeKit.kit C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
  block recs g pre gens contextual phi base xs trees prefixFit execution).
Local Abbreviation component:=(SourceCallCandidateLanding.component C M H envC middle own currentPresentations ns(passShape q)recs).
Local Abbreviation related:=(SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
  (map cv_type(passFormers q))ctx recs ns).
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Local Abbreviation fits:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation constructors:=(fun c=>length(majorCtors(SourceTargetClasses.major recs c))).
Local Abbreviation point:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Definition calls:=GeneratedCallData.Calls C M H(em_cval middle)envC phi point base
  (GeneratedCallData.data g(passReading q))xs.
Local Definition data c b cb rel:=SourceConstructedClassKitData.checked C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution c b cb rel.
Local Definition nodeBound c b cb rel:=proj1(data c b cb rel).
Local Definition memberBound c b cb rel:=proj1(proj2(data c b cb rel)).
Local Definition indexEqual c b cb rel:=proj1(proj2(proj2(data c b cb rel))).
Local Definition carrierEqual c b cb rel:=proj1(proj2(proj2(proj2(data c b cb rel)))).
Local Definition injectionEqual c b cb rel:=proj1(proj2(proj2(proj2(proj2(data c b cb rel))))).
Local Definition fitsEqual c b cb rel:=proj2(proj2(proj2(proj2(proj2(data c b cb rel))))).
Local Definition constructorBound:=SourceConstructedClassConstructorBound.checked C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution.
Local Definition landing:=SourceConstructedCallLanding.checked C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution recorded.
Definition kit:=NestedNodeCalls.kit C M H baseKit(length recs)related component indices carrier calls
  nodeBound memberBound indexEqual.
Definition predecessors:=NestedNodeCalls.classPredecessors C M(length recs)indices carrier calls.
Definition decoding:=NestedClassInd.Decoded C M(length recs)constructors indices injection fits.
Theorem induction:forall Q:V->Prop,
  (forall u,P.mem C u(UnionRecursion.unionSet C M(length recs)indices carrier)->
    (exists e,decoding u e /\forall v,P.mem C v(predecessors e)->Q v)->Q u)->
  forall u,P.mem C u(UnionRecursion.unionSet C M(length recs)indices carrier)->Q u.
Proof.
  apply(NestedPresentedInd.induction C M H baseKit(length recs)(fun _=>True)related component
    constructors indices carrier injection fits calls).
  - intros c cb chosen;exact(SourceExecutedClassCoverage.checked _ _ _ _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)
      (NestedPassFacts.context _ _ _ _ _ _ _ source)execution envC nested block recs g pre gens facts c cb).
  - exact nodeBound.
  - exact memberBound.
  - exact indexEqual.
  - exact carrierEqual.
  - exact injectionEqual.
  - exact constructorBound.
  - intros c b cb rel t j fs fit;exact(proj2(fitsEqual c b cb rel t j fs)fit).
  - exact landing.
  - intros c cb impossible;exfalso;apply impossible;exact I.
Qed.
Theorem decoding_cover:forall u,P.mem C u(UnionRecursion.unionSet C M(length recs)indices carrier)->
  exists e,decoding u e.
Proof.
  apply(induction(fun u=>exists e,decoding u e));intros u member[e[decoded priorCalls]];exists e;exact decoded.
Qed.
End Constructed.
End SourceConstructedClassInd.
Print Assumptions SourceConstructedClassInd.kit.
Print Assumptions SourceConstructedClassInd.induction.
