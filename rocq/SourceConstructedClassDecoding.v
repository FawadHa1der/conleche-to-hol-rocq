(** Positive stored class payloads have unique constructor/field
    decoding. Both fits and injection are the actual returned class
    projections, and the stored clause comes from the constructed model. *)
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
  SourceCallCandidateLanding StoredGroupCoordinates NestedStageReadings SourceReturnedClassPoint SourceClassPoint SourceConstructedClassStorage NestedClassInd UnionRec SourceExecutedClassCoverage StoredClassFamily.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassDecoding.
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
Theorem injection_unique:forall ns c b,c<length recs->
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs ns c b->forall phi,
  StoredLfpDatum.level(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)<>0->forall base xs t j fs t' j' fs',
  SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c t j fs->
  SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c t' j' fs'->
  SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi c j fs=
    SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi c j' fs'->j=j' /\fs=fs'.
Proof.
  intros ns c b cb related phi positive base xs t j fs t' j' fs' fit fit' equal.
  pose proof(SourceConstructedClassStorage.clause C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts ns c b cb related)as stored.
  pose proof(proj2(SourceConstructedClassStorage.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts ns c b cb related))as member.
  eapply(StoredLfpDatum.injection_injective C M H _ (em_cval middle)stored _ positive _
    (Nat.lt_le_trans _ _ _ member(StoredLfpDatum.members_first C M H _ _ stored))j fs j' fs').
  - exact(proj1 fit).
  - exact(proj1 fit').
  - exact(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _(proj1(proj2 fit))).
  - exact(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _(proj1(proj2 fit'))).
  - exact equal.
Qed.
End Constructed.
End SourceConstructedClassDecoding.
Print Assumptions SourceConstructedClassDecoding.injection_unique.
