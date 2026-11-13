(** Pointwise universe invariance of the actual returned class families.
    All stored syntax, clauses, bounds and parameter fits come from the accepted stages. *)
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
  SourceCallCandidateLanding StoredGroupCoordinates NestedStageReadings SourceReturnedClassPoint SourceClassPoint SourceConstructedClassStorage SourceConstructedPassForest StoredLevelSyntax NestedStoredLevelSyntax SourceConstructedClassReading SourceClassLevelReading GeneratedCallLevelReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassLevelReading.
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
Variables(phi psi:Name->nat)(base:nat->V).
Hypothesis equal:forall n,phi n=psi n.
Theorem point:forall c is,SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi c is=
  SourceClassPoint.point C M own allBlocks envC(passShape q)recs psi c is.
Proof.
  intros;apply SourceClassLevelReading.point;[exact equal|apply SourceConstructedClassReading.syntax].
Qed.
Theorem indices:forall xs c,SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c=
  SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs psi base xs c.
Proof.
  intros;apply SourceClassLevelReading.indices.
  - exact(em_cval_congr middle).
  - exact equal.
  - apply NestedStoredLevelSyntax.holds.
  - apply SourceConstructedClassReading.syntax.
Qed.
Variables(xs:list V).
Hypothesis prefixFit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Lemma prefixFit':HoleMonotonicity.SpineFit(em_cval middle)envC psi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Proof.
  exact(proj1(GeneratedCallLevelReading.spine C M H(em_cval middle)envC phi psi(em_cval_congr middle)equal
    (FlatTelescopeAccessibility.readFields 0 pre)base xs)prefixFit).
Qed.
Local Lemma parameters:forall c,c<length recs->StoredLfpDatum.ParameterSat C M H
  (SourceCanonicalClasses.datum own allBlocks envC recs c)(SourceCanonicalClasses.levels envC recs phi c)
  (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
Proof.
  intros c cb;exact(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit).
Qed.
Local Lemma parameters':forall c,c<length recs->StoredLfpDatum.ParameterSat C M H
  (SourceCanonicalClasses.datum own allBlocks envC recs c)(SourceCanonicalClasses.levels envC recs psi c)
  (SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs psi base xs c).
Proof.
  intros c cb;exact(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts psi base xs c cb prefixFit').
Qed.
Theorem carrier:forall c,c<length recs->
  SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c=
  SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs psi base xs c.
Proof.
  intros c cb;apply SourceClassLevelReading.carrier.
  - exact(em_cval_congr middle).
  - exact equal.
  - apply SourceConstructedClassReading.syntax.
  - exact(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb).
  - exact(SourceConstructedClassReading.bounded C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb).
  - exact(parameters c cb).
  - exact(parameters' c cb).
Qed.
Theorem injection:forall c,c<length recs->forall j fs,
  SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi c j fs=
  SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs psi c j fs.
Proof.
  intros c cb j fs;apply SourceClassLevelReading.injection with (C:=C)(M:=M)(H:=H)(cval:=em_cval middle).
  - exact equal.
  - apply SourceConstructedClassReading.syntax.
  - exact(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb).
Qed.
Theorem fitted:forall c,c<length recs->forall t j fs,
  SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c t j fs<->
  SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs psi base xs c t j fs.
Proof.
  intros c cb t j fs;apply SourceClassLevelReading.fitted.
  - exact(em_cval_congr middle).
  - exact equal.
  - apply SourceConstructedClassReading.syntax.
  - exact(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb).
  - exact(parameters c cb).
  - exact(parameters' c cb).
Qed.
End Constructed.
End SourceConstructedClassLevelReading.
Print Assumptions SourceConstructedClassLevelReading.carrier.
Print Assumptions SourceConstructedClassLevelReading.fitted.
