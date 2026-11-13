(** Admitted candidate and true valuations form the old positivity
    HoleFrame relation while both satisfy the current model context.
    This bridges local reflected checking without new-model checker laws. *)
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
  SourceConstructedNodeState SourceConstructedOwnParameters SourceNodeTop SourceNodeHoleSubset SourceHoleFrameReindex NestedRootContext FlatPosMono
  SourceConstructedRootAdmission SourceStoredFoundation SourceFoundation NestedStoredHoleContext SourceNodeChildAdmission SourceNodeParents SourceExecutedNodeParents
  SourceNodeOwners SourceNodeAdmissible StoredGroupValues NestedRec Tuple
  SourceConstructedFullContext SourceConstructedTrueParameters SourceContextValuation NestedContextSyntax NestedContextReindex NestedPosReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedHoleRelation.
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
  forall G,(forall b m t y,G b m t y->SourceNodeAdmissible.trueElement C M H(em_cval middle)envC next own allBlocks ns phi base xs b m t y)->
  forall b,0<b->b<=length ns->forall owner,
  let prog:=SourcePosTree.ancestor(SourceNodeOwners.entry ns b)in
  let R:=fun rho tau=>SourceNodeAdmissible.Val C M H(em_cval middle)envC next own allBlocks ns phi base xs root owner G prog rho /\
    tau=SourceNodeValuation.trueVal C M H(em_cval middle)envC phi next base xs prog in
  FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))R /\
  forall rho tau,R rho tau->Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))rho /\
    Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))tau.
Proof.
  intros phi base xs trees fit execution ns par G valid b positive bound owner prog R.
  assert(unique:NoDup(ctxNames ctx)).
  { apply(NestedPassFacts.names_unique _ _ _ _ _ _ _ source).
    destruct(checkBlock_run _ _ _ _ _(NestedConstructorConstruction.accepted_run C M H env old mode fuel decl raw q out result))as[ctors[unique rest]];exact unique. }
  pose proof(NestedRootContext.checked _ _ _ _ _ _ _ _ _(NestedPassFacts.formers _ _ _ _ _ _ _ source)
    (NestedPassFacts.context _ _ _ _ _ _ _ source)unique)as root_ok.
  pose proof(proj1(SourceHoleFrameReindex.root ctx(Env_find envC)
    (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result)))root_ok)as current_root.
  destruct(SourceNodeHoleSubset.checked C M H TupleExt envC middle next own currentPresentations
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.syntax C M H _ _ _ currentSigned)
    (SourceSignedContext.readings C M H _ _ _ currentSigned)(SourceSignedContext.levels C M H _ _ _ currentSigned)
    (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))ns par phi base xs root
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
    (SourceExecutedNodeParents.checked _ _ _ _ _ execution)
    (fun t inside=>SourceConstructedNodeState.frames C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (fun t inside=>SourceConstructedNodeState.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    (fun t inside=>SourceConstructedNodeState.contexts C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested table rd initial cvs block recs g pre gens facts phi base xs trees t fit execution inside)
    G valid b positive bound current_root owner)as[related satisfied].
  split.
  - exact(proj2(SourceHoleFrameReindex.frame ctx(Env_find envC)
      (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))prog _ R)related).
  - intros rho tau relation;rewrite(NestedContextSyntax.variables ctx(Env_find envC)
      (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q out result))).
    exact(satisfied rho tau relation).
Qed.
End Constructed.
End SourceConstructedHoleRelation.
Print Assumptions SourceConstructedHoleRelation.checked.
