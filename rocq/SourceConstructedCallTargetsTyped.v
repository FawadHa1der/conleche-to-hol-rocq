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
From ConLeche Require Import SourceConstructedTrueCallerClass SourceConstructedTrueCallVisit SourceConstructedTrueLanding.
From ConLeche Require Import SourceConstructedCallTyping SourceConstructedPassForest SourceExecutedClassCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallTargetsTyped.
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
Theorem tagged:forall c t j fs,c<length recs->P.mem C t(indices c)->fitted c t j fs->
  forall c' t' y,calls c j fs(UnionRecursion.tagged C M c' t' y)->
  c'<length recs /\P.mem C t'(indices c') /\P.mem C y(P.app C M(carrier c')t').
Proof.
  intros c t j fs cb index fits c' t' y called.
  destruct(SourceConstructedPassForest.checked C M H env old prior mode fuel decl raw q out result)
    as[trees[recorded[execution[visits coverage]]]].
  destruct(coverage envC nested block recs g pre gens facts c cb)as[b related].
  destruct(SourceConstructedClassKitData.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution c b cb related)
    as[bound[member[indicesEqual[carrierEqual[injectionEqual fitsEqual]]]]].
  apply(SourceConstructedCallTyping.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution recorded
    c b cb related t j fs).
  - exact(eq_ind _ (fun A=>P.mem C t A)index _ indicesEqual).
  - exact(proj1(fitsEqual t j fs)fits).
  - exact called.
Qed.
Theorem checked:forall c t j fs,c<length recs->P.mem C t(indices c)->fitted c t j fs->
  forall z,calls c j fs z->P.mem C z(UnionRecursion.unionSet C M(length recs)indices carrier).
Proof.
  intros c t j fs cb index fits z called.
  destruct called as[row[listed[args[fit ->]]]].
  set(target:=GeneratedCallData.targetValue C M H(em_cval middle)envC phi point base row xs fs args).
  assert(actual:calls c j fs target)by(exists row;split;[exact listed|exists args;split;[exact fit|reflexivity]]).
  destruct(tagged c t j fs cb index fits _ _ _ actual)as[bounded[index' element]].
  apply(proj2(UnionRecursion.mem_unionSet C M H _ _ _ _));exists(GeneratedCallData.callee row);split;[exact bounded|].
  eexists;split;[exact index'|eexists;split;[exact element|reflexivity]].
Qed.
End Constructed.
End SourceConstructedCallTargetsTyped.
Print Assumptions SourceConstructedCallTargetsTyped.checked.
