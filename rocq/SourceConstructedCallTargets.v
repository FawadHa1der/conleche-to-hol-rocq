(** Select the fixed actual call target before candidate valuations.
    Accepted class checks, original positivity runs and direct-root
    provenance derive both Related and the actual child owner equation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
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
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop
  SourceConstructedCallFacts SourceCallDirectTarget SourceReturnedClassCoverage CallLeafReadback NestedFieldLeaf
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallTargets.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck.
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
Theorem checked:forall trees,
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->
  let ns:=SourcePosTree.forest trees in let par:=SourceNodeParents.pointers trees in
  forall phi base xs owner G prog sigma,
  SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root owner G prog sigma->
  forall caller c leaf sub n us prefix fvs i vs,
  caller<S(length ns)->c<length recs->NestedFieldLeaf.Leaf ctx prog leaf sub->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true->
  (forall t,In t sub->In t ns)->
  (forall t,In t sub->caller=0 \/In t(SourcePosTree.children(SourceNodeOwners.entry ns caller)))->
  (caller=0->prog=[])->(0<caller->forall i,owner i=SourceDirectCallee.walkOwner ns par caller i)->
  CallLeafReadback.Origin ctx prog leaf n us prefix->n=majorInd(SourceTargetClasses.major recs c)->
  let major:=SourceTargetClasses.major recs c in
  let image:=RestoredTelescopeSyntax.imagesAfter
    (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs in
  targetClassMatch(CoreKnot.opsAt mode fuel)envC(passShape q)(map cv_type(passFormers q))
    (majorOpeners major)(majorLevels major)(majorArgs major)us
    (firstn(majorNumParams major)(prefix++map(replaceFVars image)(getAppArgs leaf)))=ret true->
  exists b,SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs ns c b /\
    SourceCallLeafTarget.Cases ctx ns owner caller(passShape q)recs c prog leaf sub us prefix b /\
    (forall n lv,getAppFn leaf=EConst n lv->SourceDirectCallee.Owners ns par b owner prog).
Proof.
  intros trees execution ns par phi base xs owner G prog sigma admitted caller c leaf sub n us prefix fvs i vs
    callerBound calleeBound leafKind occurs included direct rootCase walkOwners origin named major image matcher.
  pose proof(proj1(SourceConstructedFullContext.valuation C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta ns phi base xs root owner G prog sigma)admitted)as oldVal.
  destruct(SourceConstructedCallFacts.shapes C M H env old mode fuel decl raw q out result)as[names[number count]].
  pose proof(SourceConstructedCallFacts.parameters C M H env old mode fuel decl raw q out result)as params.
  assert(paramCount:length(passParams q)=ctxNumParams ctx)by(rewrite params;exact count).
  pose proof(SourceCallLeafTarget.checked C M H(passEnv q)ctx(em_cval first)own presentations
    (SourceSignedContext.coverage C M H _ _ _ signed)(SourceSignedContext.syntax C M H _ _ _ signed)
    (SourceSignedContext.readings C M H _ _ _ signed)
    (SourceConstructorContext.separated C M H env old prior mode fuel decl raw q out result)
    (CoreKnot.opsAt mode fuel)envC(passShape q)(passParams q)(passCtors q)(passReading q)(passClasses q)
    nested(passTable q)(passFormers q)block recs g pre gens
    (SourceReturnedClassCoverage.class_run _ _ _ _ _(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))
    facts names(SourceConstructedCallFacts.unique C M H env old mode fuel decl raw q out result)number paramCount count
    (SourceConstructedCallFacts.lookup C M H env old mode fuel decl raw q out result)
    (em_cval middle)blocks ns phi base xs root owner G prog sigma
    (SourceExecutedNodeRuns.checked _ _ _ _ _ execution)oldVal caller c leaf sub n us prefix fvs i vs
    callerBound calleeBound leafKind occurs included
    ltac:(intros t inside;destruct(direct t inside)as[zero|child];[left;exact zero|right;apply SourcePosTree.root_in;exact child])
    origin named matcher)as target.
  exact(SourceCallDirectTarget.checked(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)(map cv_type(passFormers q))
    ctx recs ns par owner caller c prog leaf sub us prefix
    (SourceExecutedNodeParents.checked _ _ _ _ _ execution)callerBound rootCase walkOwners direct target).
Qed.
End Constructed.
End SourceConstructedCallTargets.
Print Assumptions SourceConstructedCallTargets.checked.
