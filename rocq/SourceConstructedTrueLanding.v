(** Discharge every static premise of actual generated-call candidate
    landing from the accepted constructor Result and fitted prefix.
    Original-context leaf evidence is transported only syntactically. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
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
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop
  SourceCallCandidateLanding SourceCallContext SourceCallLeafTarget SourceDirectCallee SourceConstructedRootContext
  SourceTargetClasses SourceFieldCallCore SourceCallLeafReading RestoredTelescopeSyntax RestoredRecursivePath SpineModel
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
From ConLeche Require Import SourceTrueCallLanding.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedTrueLanding.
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
  let ns:=SourcePosTree.forest trees in let par:=SourceNodeParents.pointers trees in
  let datum:=SourceNodeAdmissible.datum envC own allBlocks ns in
  let psi:=SourceNodeAdmissible.levels envC ns phi in
  let frame:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs in
  let component:=SourceCallCandidateLanding.component C M H envC middle own currentPresentations ns(passShape q)recs in
  forall caller c b owner prog leaf sub us prefix i rp fvs fs ds,
  let sigma:=SourceNodeValuation.trueVal C M H(em_cval middle)envC phi ctx base xs prog in
  SourceCallLeafTarget.Cases ctx ns owner caller(passShape q)recs c prog leaf sub us prefix b->
  SourceNodeReadback.ClosedStack prog->
  SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root owner(fun _ _ _ _=>True)prog sigma->
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  let f:=RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=RestoredTelescopeSyntax.imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H envC middle ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit(em_cval middle)envC phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->
  let indices:=SourceCallLeafReading.ruleValues C M H envC middle phi base xs rp fvs fs ys
    (skipn(majorNumParams(SourceTargetClasses.major recs c))(prefix++map(replaceFVars image)(getAppArgs leaf)))in
  SourceNodeAdmissible.indexFit C M H(em_cval middle)envC next own allBlocks ns phi base xs b(component c b)indices /\
  P.mem C(SourceNodeAdmissible.point C M envC own allBlocks ns phi b(component c b)indices)
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)(component c b)) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b)(component c b))
      (SourceNodeAdmissible.point C M envC own allBlocks ns phi b(component c b)indices)).
Proof.
  intros phi base xs trees fit execution ns par datum psi frame component caller c b owner prog leaf sub us prefix i rp fvs fs ds sigma
    cases closed admitted before fieldBefore scope f vs image resultAt ys argumentFit indices.
  pose proof(SourceTrueCallLanding.checked C M H TupleExt envC middle next own currentPresentations
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.signatures C M H _ _ _ currentSigned)
    (SourceSignedContext.syntax C M H _ _ _ currentSigned)(SourceSignedContext.readings C M H _ _ _ currentSigned)
    (SourceSignedContext.levels C M H _ _ _ currentSigned)
    (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))ns phi base xs root
    (SourceConstructedFullContext.own_recorded C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta)eq_refl eq_refl
    (SourceConstructedRootAdmission.common C M H env old mode fuel sourceNp decl raw q out result shape)
    (proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source))))))
    (NestedStoredHoleContext.parameters_bound C M H env old mode fuel decl raw q out result
      (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)))verified)
    (proj1(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit))
    (NestedStoredDatum.parameters C M H env old mode fuel decl raw q out result phi)
    (SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested table rd initial cvs block recs g pre gens base xs facts fit)
    (SourceConstructedTrueContexts.parameters C M H env old mode fuel decl raw q out result)
    (SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)
    (fun t inside=>SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (fun t inside=>SourceConstructedNodeState.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (passShape q)recs caller c b owner prog leaf sub us prefix i rp fvs fs ds)as landing.
  destruct(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result)as[inds[containers groups]].
  specialize(landing(SourceCallContext.cases ctx(Env_find envC)inds containers _ _ _ _ _ _ _ _ _ _ _ _ cases)
    closed).
  rewrite <-(SourceContextValuation.true_value C M H(em_cval middle)envC ctx(Env_find envC)phi base xs prog)in landing.
  specialize(landing admitted before fieldBefore scope(SourceConstructedRootContext.arities C M H env old mode fuel decl raw q out result phi)).
  rewrite <-(NestedContextReindex.hole_image ctx(Env_find envC))in landing.
  exact(landing(proj1(SourceCallContext.result ctx(Env_find envC)C M H envC middle phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs))resultAt)
    ys argumentFit).
Qed.
End Constructed.
End SourceConstructedTrueLanding.
Print Assumptions SourceConstructedTrueLanding.checked.
