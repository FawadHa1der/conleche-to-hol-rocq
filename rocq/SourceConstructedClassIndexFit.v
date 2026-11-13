(** Actual returned classes and related executed nodes have the same
    fitting raw index lists, including Prop-valued index telescopes. *)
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
  SourceExecutedNodeScopes SourceNodeScopes NestedPosDeriv SourceConstructedOutsideIndexFit
  SourceConstructedOwnClass SourceConstructedOwnParameters FittedSpine GeneratedClassRecursorValue SourceConstructedClassCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassIndexFit.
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
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs(SourcePosTree.SourcePosTree.forest trees)c b->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  let ns:=SourcePosTree.SourcePosTree.forest trees in
  let datum:=SourceNodeAdmissible.datum envC own allBlocks ns b in
  let psi:=SourceNodeAdmissible.levels envC ns phi b in
  let frame:=SourceNodeAdmissible.frame C M H(em_cval middle)envC next ns phi base xs b in
  let m:=SourceNodeAdmissible.component envC own allBlocks ns b(majorInd(SourceTargetClasses.major recs c))in
  forall is,GeneratedClassRecursorValue.indexFit C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c is <->
    SourceNodeAdmissible.indexFit C M H(em_cval middle)envC next own allBlocks ns phi base xs b m is.
Proof.
  intros phi base xs trees c b execution cb related fit ns datum psi frame m.
  pose proof related as relation;destruct related as[[zero[k ownMajor]]|[positive[bounded[run matched]]]].
  - subst b.
    pose proof(proj2(proj2(proj2(SourceConstructedClassCoordinates.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts trees c 0 execution cb relation))))as sameMember.
    pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)))))as count.
    intro is;unfold GeneratedClassRecursorValue.indexFit,SourceNodeAdmissible.indexFit.
    rewrite sameMember.
    unfold SourceCanonicalClasses.datum,SourceCanonicalClasses.levels,SourceCanonicalClasses.frame,
      SourceTargetClasses.datum,SourceTargetClasses.levels,SourceTargetClasses.frame;rewrite ownMajor.
    change(HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues own)(StoredLfpDatum.frozenEnv own)phi
      (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP(passShape q))xs)base)(StoredLfpDatum.indexFields own m phi)is <->
      HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues own)(StoredLfpDatum.frozenEnv own)phi
      (HoleMonotonicity.consList(firstn(ctxNumParams ctx)xs)base)(StoredLfpDatum.indexFields own m phi)is).
    rewrite count;reflexivity.
  - exact(SourceConstructedOutsideIndexFit.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees c b execution cb
      (proj1 matched)relation fit).
Qed.
End Constructed.
End SourceConstructedClassIndexFit.
Print Assumptions SourceConstructedClassIndexFit.checked.
