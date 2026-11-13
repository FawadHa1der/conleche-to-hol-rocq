(** The actual constructed graph types a proof-free, fully curried
    generated recursor value and supplies its full application equation.
    Only the generated bound/step typing and elimination regime remain
    inputs; class guards and recursive graph membership are derived. *)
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
  SourceClassPoint GeneratedCallData NestedPresentedInd NestedClassInd NestedNodeCalls NestedNodeInd UnionRec NestedPosRecords
  SourceConstructedClassInd SourceConstructedPassForest SourceConstructedClassInduction SourceConstructedClassGraphData
  GraphRec Family SourceConstructedClassGraph SourceConstructedClassGuard GeneratedClassRecursorValue SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCurriedGraph.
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
Variables(phi:Name->nat)(base:nat->V)(outLevel:nat)
  (boundAt:list V->V->V)(stepAt:list V->nat*(nat*list V)->V->V).
Local Abbreviation fit xs:=(HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs).
Local Abbreviation universe:=(GeneratedClassRecursorValue.universe C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation decoding:=(GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Local Abbreviation predecessors:=(GeneratedClassRecursorValue.predecessors C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base).
Local Abbreviation point:=(GeneratedClassRecursorValue.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base).
Definition recursor:=GeneratedClassRecursorValue.recursor C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base outLevel boundAt stepAt.
Definition value:=GeneratedClassRecursorValue.value C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)pre phi base outLevel boundAt stepAt.
Definition type:=GeneratedClassRecursorValue.type C M H own allBlocks(em_cval middle)envC(passShape q)recs pre phi base boundAt.
Hypothesis bound_typed:forall xs,fit xs->forall u,P.mem C u(universe xs)->P.mem C(boundAt xs u)(typeU outLevel).
Hypothesis step_typed:forall xs,fit xs->forall u,P.mem C u(universe xs)->forall e,decoding xs u e->forall G,
  P.mem C G(P.piSet C M(predecessors xs e)(boundAt xs))->P.mem C(stepAt xs e G)(boundAt xs u).
Hypothesis regime:outLevel=0 \/Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0.
Theorem recursor_mem:forall xs,fit xs->forall u,P.mem C u(universe xs)->P.mem C(recursor xs u)(boundAt xs u).
Proof.
  intros xs prefixFit;exact(SourceConstructedClassGraph.recursor_mem C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit outLevel
    (boundAt xs)(stepAt xs)(bound_typed xs prefixFit)(step_typed xs prefixFit)regime).
Qed.
Theorem value_mem:forall c,c<length recs->P.mem C(value c)(type c).
Proof.
  apply(GeneratedClassRecursorValue.value_mem C M H own allBlocks(em_cval middle)envC(passShape q)recs
    g(passReading q)pre phi base outLevel boundAt stepAt).
  - intros xs prefixFit c cb;exact(SourceConstructedClassGuard.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit).
  - exact bound_typed.
  - exact recursor_mem.
Qed.
Theorem full_rule:forall c xs is x e,fit xs->
  GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is->
  P.mem C x(P.app C M(carrier xs c)(point c is))->
  decoding xs(UnionRecursion.tagged C M c(point c is)x)e->
  SpineModel.apps(value c)(xs++is++[x])=stepAt xs e(P.graph C(recursor xs)(predecessors xs e)).
Proof.
  intros c xs is x e prefixFit indexFit majorFit decoded.
  etransitivity;[exact(GeneratedClassRecursorValue.full_app C M H own allBlocks(em_cval middle)envC(passShape q)recs
    g(passReading q)pre phi base outLevel boundAt stepAt c xs is x prefixFit indexFit majorFit)|].
  exact(SourceConstructedClassGraph.recursor_equation C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs prefixFit outLevel
    (boundAt xs)(stepAt xs)(bound_typed xs prefixFit)(step_typed xs prefixFit)regime _ e decoded).
Qed.
End Constructed.
End SourceConstructedCurriedGraph.
Print Assumptions SourceConstructedCurriedGraph.value_mem.
Print Assumptions SourceConstructedCurriedGraph.full_rule.
