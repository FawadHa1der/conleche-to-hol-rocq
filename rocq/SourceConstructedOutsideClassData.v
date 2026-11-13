(** Actual returned outside classes and their reached nodes share every
    stored data projection. Original parameter checks, current comparison
    calls and the exact executed forest discharge the semantic premises. *)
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
  SourceExecutedNodeScopes SourceNodeScopes NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOutsideClassData.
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
Theorem checked:forall phi base xs trees c b,
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->c<length recs->
  majorMember(SourceTargetClasses.major recs c)=None->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs(SourcePosTree.SourcePosTree.forest trees)c b->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  let ns:=SourcePosTree.SourcePosTree.forest trees in
  let datum:=SourceNodeAdmissible.datum envC own allBlocks ns b in
  let psi:=SourceNodeAdmissible.levels envC ns phi b in
  let frame:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs b in
  let m:=SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c))in
  SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c=
    StoredLfpDatum.indices C M H datum psi frame m /\
  SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c=
    StoredLfpDatum.carrier C M H datum psi frame m /\
  (forall j fs,SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi c j fs=
    StoredLfpDatum.injection datum psi m j fs) /\
  (forall t j fs,SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c t j fs<->
    StoredLfpDatum.Fits C M H datum psi frame(StoredLfpDatum.carrier C M H datum psi frame)t m j fs).
Proof.
  intros phi base xs trees c b execution cb outside related fit ns datum psi frame m.
  destruct related as[[zero[k selected]]|[positive[bounded[oldRun matched]]]];[rewrite outside in selected;discriminate|].
  pose proof(SourceNodeOwners.entry_in ns b positive bounded)as inside.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)context)as params.
  pose proof facts as actual;rewrite params in actual.
  destruct(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[enough[size[prefix[openers[variables[parameterSat closedParams]]]]]].
  pose proof(proj1(Forall_forall _ _)(SourceConstructedNodeState.runs C M H env old prior mode fuel decl raw q out result trees execution)
    _ inside)as run.
  pose proof(proj1(SourceNodeMatchReindex.matches ctx(Env_find envC)(CoreKnot.opsAt mode fuel)envC(passShape q)
    (map cv_type(passFormers q))(SourceTargetClasses.major recs c)(SourceNodeOwners.entry ns b))matched)as matching.
  pose proof(proj1(proj1(Forall_forall _ _)(SourceExecutedNodeScopes.checked _ _ _ _ _ execution)_ inside))as stack.
  assert(nodeParameters:StoredLfpDatum.ParameterSat C M H datum psi frame).
  { unfold datum,psi,frame,SourceNodeAdmissible.datum,SourceNodeAdmissible.levels.
    rewrite(SourceNodeCoordinates.datum _ own allBlocks envC ns b positive),
      (SourceNodeCoordinates.levels envC ns phi b positive),
      (SourceNodeAdmissible.frame_positive C M H(em_cval middle)envC next ns phi base xs b positive).
    exact(SourceConstructedNodeState.parameters C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
      block recs g pre gens actual phi base xs trees _ fit execution inside). }
  exact(SourceMatchedParameterClassData.checked_at C M H TupleExt envC middle next own currentPresentations
    (SourceSignedContext.coverage C M H _ _ _ currentSigned)(SourceSignedContext.syntax C M H _ _ _ currentSigned)
    (SourceSignedContext.readings C M H _ _ _ currentSigned)(SourceSignedContext.signatures C M H _ _ _ currentSigned)
    (SourceSignedContext.level_syntax C M H _ _ _ currentSigned)
    ltac:(intros d hd;exact(StoredFormerSyntax.levels _ _ d(SourceSignedContext.syntax C M H _ _ _ currentSigned d hd)))
    phi(CoreKnot.opsAt mode fuel)
    (SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.middle_calls C M H env old mode fuel decl raw q out result phi mode fuel verified))
    (SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.middle_calls C M H env old mode fuel decl raw q out result phi mode fuel verified))
    (NestedPosReindex.pinned(CoreKnot.opsAt mode fuel)(passEnv q))(passShape q)recs(map cv_type(passFormers q))c ns b base xs
    positive run matching ltac:(rewrite openers;exact variables)
    (SourceConstructedFormerSignatures.checked C M H env old mode fuel sourceNp decl raw q out result shape)
    ltac:(rewrite openers,(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)))));exact enough)
    size enough ltac:(rewrite openers;exact parameterSat)closedParams stack
    (SourceConstructedClassParameters.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb outside size fit)
    nodeParameters prefix).
Qed.
End Constructed.
End SourceConstructedOutsideClassData.
Print Assumptions SourceConstructedOutsideClassData.checked.
