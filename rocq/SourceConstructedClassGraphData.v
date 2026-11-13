(** The actual returned class graph has inhabited decoded constructors
    and positive-payload uniqueness. Coverage and injection membership
    are derived from the same executed forest and constructed node kit. *)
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
  SourceConstructedClassDecoding SourceExecutedClassCoverage NestedClassInd UnionRec SourceConstructedClassUniverse.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassGraphData.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V)(trees:list NestedPositivity.PosTree).
Hypothesis prefixFit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Hypothesis execution:SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees.
Local Abbreviation ns:=(SourcePosTree.SourcePosTree.forest trees).
Local Abbreviation baseKit:=(SourceConstructedNodeKit.kit C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested(passTable q)(passReading q)(passClasses q)(passFormers q)
  block recs g pre gens contextual phi base xs trees prefixFit execution).
Local Abbreviation component:=(SourceCallCandidateLanding.component C M H envC middle own currentPresentations ns(passShape q)recs).
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Local Abbreviation fits:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Definition decoding:=NestedClassInd.Decoded C M(length recs)
  (fun c=>length(majorCtors(SourceTargetClasses.major recs c)))indices injection fits.
Lemma covered:forall c,c<length recs->exists b,
  SourceReturnedClassCoverage.Related(CoreKnot.opsAt mode fuel)(passEnv q)envC(passShape q)
    (map cv_type(passFormers q))ctx recs ns c b.
Proof.
  exact(SourceExecutedClassCoverage.checked _ _ _ _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)
    (NestedPassFacts.context _ _ _ _ _ _ _ source)execution envC nested block recs g pre gens facts).
Qed.
Theorem injection_mem:forall c t j fs,c<length recs->P.mem C t(indices c)->fits c t j fs->
  P.mem C(injection c j fs)(P.app C M(carrier c)t).
Proof.
  intros c t j fs cb index fit;destruct(covered c cb)as[b related].
  destruct(SourceConstructedClassKitData.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees prefixFit execution
    c b cb related)as[nb[mb[ie[ce[je fe]]]]].
  fold indices in ie;fold carrier in ce;fold injection in je;fold fits in fe.
  rewrite ce,je;apply(NestedClause.injection_mem C M(NestedRecursion.clause C M baseKit b)H
    (NestedRecursion.trueFrame C M baseKit b)(NestedRecursion.true_ok C M baseKit b nb)
    (component c b)mb t).
  - rewrite ie in index;exact index.
  - exact(proj1(fe t j fs)fit).
Qed.
Theorem decoding_mem:forall u e,decoding u e->P.mem C u(UnionRecursion.unionSet C M(length recs)indices carrier).
Proof.
  intros u[c[j fs]][cb[jb[t[index[fit equal]]]]];cbn[fst snd]in *;subst u.
  apply(UnionRecursion.tagged_mem C M H);[exact cb|exact index|exact(injection_mem c t j fs cb index fit)].
Qed.
Theorem unique_positive:
  (forall c,c<length recs->StoredLfpDatum.level(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)<>0)->
  forall u e e',decoding u e->decoding u e'->e=e'.
Proof.
  intros positive u[c[j fs]][c'[j' fs']][cb[jb[t[index[fit equal]]]]][cb'[jb'[t'[index'[fit' equal']]]]].
  cbn[fst snd]in *.
  assert(same:UnionRecursion.tagged C M c t(injection c j fs)=UnionRecursion.tagged C M c' t'(injection c' j' fs'))by(congruence).
  apply(UnionRecursion.tagged_inj C M H)in same as[cc[tt ii]];subst c' t'.
  destruct(covered c cb)as[b related].
  destruct(SourceConstructedClassDecoding.injection_unique C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts ns c b cb related phi(positive c cb)
    base xs t j fs t j' fs' fit fit' ii)as[jj ff].
  subst j' fs';reflexivity.
Qed.
Theorem unique_block:Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0->
  forall u e e',decoding u e->decoding u e'->e=e'.
Proof.
  intro positive;apply unique_positive;intros c cb.
  rewrite(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb prefixFit).
  exact positive.
Qed.
End Constructed.
End SourceConstructedClassGraphData.
Print Assumptions SourceConstructedClassGraphData.injection_mem.
Print Assumptions SourceConstructedClassGraphData.decoding_mem.
Print Assumptions SourceConstructedClassGraphData.unique_positive.
Print Assumptions SourceConstructedClassGraphData.unique_block.
