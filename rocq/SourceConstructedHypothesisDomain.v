(** Each actual generated graph IH has its exact source-generated domain. *)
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
From ConLeche Require Import SourceConstructedTrueCallerClass SourceConstructedTrueCallVisit SourceConstructedTrueLanding.
From ConLeche Require Import SourceConstructedCallTyping SourceConstructedPassForest SourceExecutedClassCoverage.
From ConLeche Require Import SourceConstructedCallTargetsTyped SourceConstructedClassBound GeneratedClassMinor GeneratedClassHypothesis.
From ConLeche Require Import SourceConstructedCallRowTargets SourceConstructedHypothesisTyping SourceConstructedClassReading GeneratedClassBound GeneratedCallIHReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedHypothesisDomain.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V).
Hypothesis prefixFit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation fitted:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation point:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation calls:=(GeneratedCallData.Calls C M H(em_cval middle)envC phi point base(GeneratedCallData.data g(passReading q))xs).
Local Abbreviation bound:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi xs).
Theorem domain:forall c t j fs row,c<length recs->P.mem C t(indices c)->fitted c t j fs->
  In row(GeneratedCallData.data g(passReading q)c j)->
  GeneratedClassHypothesis.type C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base row xs fs bound=
  GeneratedCallIHReading.domain C M H(em_cval middle)envC phi row
    (GeneratedClassMinor.motiveValue C M g(passReading q)xs(GeneratedCallData.callee row))
    (HoleMonotonicity.consList(xs++fs)base).
Proof.
  intros c t j fs row cb index fits listed.
  apply(GeneratedClassHypothesis.domain C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
  intros args argumentFit.
  destruct(SourceConstructedCallRowTargets.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit
    c t j fs cb index fits row listed args argumentFit)as[calleeBound[rawFit valueMember]].
  apply(GeneratedClassBound.target C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base xs).
  - intros k kb;exact(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts k kb).
  - intros k kb;exact(SourceConstructedClassReading.bounded C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts k kb).
  - intros k kb;exact(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs k kb prefixFit).
  - exact calleeBound.
  - exact rawFit.
Qed.
Theorem checked:forall c t j fs row,c<length recs->P.mem C t(indices c)->fitted c t j fs->
  In row(GeneratedCallData.data g(passReading q)c j)->forall F,
  P.mem C F(P.piSet C M(NestedNodeCalls.classPredecessors C M(length recs)indices carrier calls(c,(j,fs)))bound)->
  P.mem C(GeneratedClassMinor.hypothesis C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base row xs fs F)
    (GeneratedCallIHReading.domain C M H(em_cval middle)envC phi row
      (GeneratedClassMinor.motiveValue C M g(passReading q)xs(GeneratedCallData.callee row))
      (HoleMonotonicity.consList(xs++fs)base)).
Proof.
  intros c t j fs row cb index fits listed F recursive.
  rewrite <-(domain c t j fs row cb index fits listed).
  exact(SourceConstructedHypothesisTyping.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit
    c t j fs row cb index fits listed F recursive).
Qed.
End Constructed.
End SourceConstructedHypothesisDomain.
Print Assumptions SourceConstructedHypothesisDomain.checked.
