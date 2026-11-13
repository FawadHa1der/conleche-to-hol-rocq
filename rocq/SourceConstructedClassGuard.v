(** A fitted actual generated prefix satisfies every returned class
    guard. Own frozen parameters and the exact source prefix domains
    are derived from the accepted constructor result and original checks. *)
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
  SourceConstructedOwnClass SourceConstructedOwnParameters FittedSpine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassGuard.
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
Theorem checked:forall phi base xs c,c<length recs->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  SourceCanonicalClasses.guard C M H own(em_cval middle)envC(passShape q)recs phi base xs c.
Proof.
  intros phi base xs c cb fit.
  destruct(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[enough[size[prefix more]]].
  unfold SourceCanonicalClasses.guard,SourceTargetClasses.guard.
  destruct(majorMember(SourceTargetClasses.major recs c))as[k|]eqn:ownMajor;[split;[|exact prefix]|exact prefix].
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)context)as params.
  pose proof facts as actual;rewrite params in actual.
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context))))as number.
  apply FittedSpine.fixed.
  - rewrite length_firstn,Nat.min_l by(rewrite <-number;exact enough).
    rewrite(NestedStoredDatum.parameters C M H env old mode fuel decl raw q out result phi);symmetry;exact number.
  - pose proof(SourceConstructedOwnParameters.returned C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta phi nested(passTable q)(passReading q)(passClasses q)(passFormers q)
      block recs g pre gens base xs actual fit)as ownSat.
    unfold SourceRootValuation.parameters in ownSat;rewrite number in ownSat;exact ownSat.
Qed.
End Constructed.
End SourceConstructedClassGuard.
Print Assumptions SourceConstructedClassGuard.checked.
