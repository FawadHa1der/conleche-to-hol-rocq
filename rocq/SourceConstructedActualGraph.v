(** Complete graph recursion for actual accepted generated classes.
    Motive/step typing, call induction and all decoding regimes, including
    singleton Prop-to-Type elimination, are derived from executed checks. *)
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
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator
  StoredClassTarget StoredGroupCoordinates StoredClassArity StoredFormerSyntax ClassGeneratedInputs ClassOutsideFacts LevelCompare CtorReturn FieldInvariants
  SourceConstructedOwnSelection SourceConstructedOutsideSelection SourceReturnedClassRows NestedStoredMetadata AcceptedFormerDomains BlockRecCheck
  SourceConstructedClassContext SourceTargetKeyFrame PrefixParameterValues GeneratedMajorReading SourceFrame FlatPosMono OpenTyping SourceReturnedOwnMetadata SourceConstructedGeneratedFrame SourceConstructedGeneratedSelection
  SourceConstructedClassReading StoredGeneratedIndexReading StoredGeneratedMajorReading StoredUniverseProducts StoredUniverseReading
  StoredUniverseCarrier StoredParameterLevels StoredFormerLevels StoredFormerSignature StoredLevelSyntax
  GeneratedMotiveReading RecursiveHypothesis TupleTower SourceClassPoint StoredClassFamily OpenSyntaxFacts.
From ConLeche Require Import SourceConstructedGeneratedReading GeneratedClassMinor GeneratedPrefixValues MotiveSlotFacts ClassFieldBounds
  FlatConstructorInstall NestedFrameCrest CachedStoredFrames CrestReading SpineModel GeneratedCallData.
From ConLeche Require Import SourceReturnedConstructorLookup SourceReturnedConstructorExecution GeneratedMinorNameSelection ClassMotiveOrder ClassCtorFacts ClassCanonicalEntry SourcePassTableScope InductiveStageScopes CachedBlockStatic SourceScopes SourceConstants AcceptedRecursorStages ContainerCtorLookup.
From ConLeche Require Import SourceConstructedMinorInputs GeneratedMinorPrefix GeneratedMinorInputScopes GeneratedMinorReading GeneratedMinorConclusion RecursorBatchFacts U4Slots GeneratedPrefixClosed GeneratedSlotList GeneratedRuleDomains GeneratedMinorNameSupport ResolvedBlockValues ReadNameSupport.
From ConLeche Require Import StoredConstructorReading StoredCtorCoverage SourceOutsideClassMetadata NestedContextReindex.
From ConLeche Require Import SourceConstructedConstructorEntry SourceConstructedConstructorSpecialization StoredGeneratedConstructorFields StoredUniverseCarrier StoredParameterLevels StoredClassFamily.
From ConLeche Require Import SourceConstructedMinorScopes SourceConstructedMinorSelection SourceConstructedRawFieldFit SourceConstructedHypothesisDomain GeneratedRowMotive FlatFieldTelescope GeneratedCallRun GeneratedMinorApplication GeneratedCallCallees GeneratedClassHypothesis NestedNodeCalls.
From ConLeche Require Import SourceConstructedRawResultIndices SourceConstructedConstructorApplication StoredFittedProjection UnionRec.
From ConLeche Require Import SourceConstructedMinorApplication SourceConstructedMinorBound GeneratedClassRecursorValue NestedClassInd.
From ConLeche Require Import SourceConstructedClassStep SourceConstructedClassBound SourceConstructedClassSingleton
  SourceConstructedClassGraph SourceConstructedClassGraphData SourceConstructedClassInduction SourceConstructedPassForest GraphRec Family.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedActualGraph.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck OpenTyping OpenSyntaxFacts FlatPositivityMono.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V).
Hypothesis fit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Local Abbreviation next:=(NestedContextReindex.withFind ctx(Env_find envC)).
Local Abbreviation currentSigned:=(SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta).
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation fitted:=(SourceCanonicalClasses.fitted C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation point:=(SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi).
Local Abbreviation calls:=(GeneratedCallData.Calls C M H(em_cval middle)envC phi point base(GeneratedCallData.data g(passReading q))xs).
Local Abbreviation bound:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi xs).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own allBlocks envC(passShape q)recs phi).
Local Abbreviation step:=(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base xs).
Local Abbreviation universe:=(GeneratedClassRecursorValue.universe C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation decoding:=(GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs).
Local Abbreviation predecessors:=(GeneratedClassRecursorValue.predecessors C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base xs).
Local Abbreviation outLevel:=(Level_eval phi(genElim g)).
Lemma bound_typed:forall u,P.mem C u universe->P.mem C(bound u)(typeU outLevel).
Proof.
  exact(SourceConstructedClassBound.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit).
Qed.
Lemma step_typed:forall u,P.mem C u universe->forall e,decoding u e->forall F,
  P.mem C F(P.piSet C M(predecessors e)bound)->P.mem C(step e F)(bound u).
Proof.
  exact(SourceConstructedClassStep.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit).
Qed.
Lemma decoding_mem:forall u e,decoding u e->P.mem C u universe.
Proof.
  exact(SourceConstructedClassGraph.decoding_mem C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit).
Qed.
Lemma predecessors_mem:forall u,P.mem C u universe->forall e,decoding u e->Families.Subset C(predecessors e)universe.
Proof. intros u member e decoded v called;exact(proj1(proj1(P.mem_sep M H _ _ _)called)). Qed.
Lemma unique:forall u,P.mem C u universe->forall e e',decoding u e->decoding u e'->
  e=e' \/forall y y',P.mem C y(bound u)->P.mem C y'(bound u)->y=y'.
Proof.
  intros u member e e' decoded decoded'.
  destruct(Nat.eq_dec outLevel 0)as[prop|large].
  - apply(GraphRecursion.huniq_of_prop C M H universe decoding bound).
    + intros v inside;rewrite <-prop;exact(bound_typed v inside).
    + exact member.
    + exact decoded.
    + exact decoded'.
  - left;destruct(Nat.eq_dec(Level_eval phi(InductiveBlocks.bs_resSort(passShape q)))0)as[zero|positive].
    + exact(SourceConstructedClassSingleton.decoding_unique C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit large zero u e e' decoded decoded').
    + destruct(SourceConstructedPassForest.checked C M H env old prior mode fuel decl raw q out result)
        as[trees[recorded[execution rest]]].
      exact(SourceConstructedClassGraphData.unique_block C M H env old prior mode fuel sourceNp decl raw q out result
        shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs trees fit execution
        positive u e e' decoded decoded').
Qed.
Lemma graph_step:forall u,P.mem C u universe->forall e,decoding u e->forall G,
  P.mem C G(P.piSet C M(predecessors e)
    (fun v=>P.app C M(GraphRecursion.gGraph C M outLevel universe decoding predecessors bound step)v))->
  P.mem C(step e G)(bound u).
Proof.
  intros u member e decoded G typed;apply(step_typed u member e decoded G).
  eapply(GraphRecursion.piSet_mono C M H);[|exact typed].
  intros v called y value;exact(GraphRecursion.gGraph_mem_B C M H outLevel universe decoding predecessors bound step
    bound_typed predecessors_mem v y(predecessors_mem u member e decoded v called)value).
Qed.
Definition kit:GraphRecursion.GraphRecKit C M H outLevel universe(nat*(nat*list V)).
Proof.
  refine{|GraphRecursion.Dec:=decoding;GraphRecursion.Pred:=predecessors;GraphRecursion.Bound:=bound;GraphRecursion.Step:=step;
    GraphRecursion.hpred:=predecessors_mem;GraphRecursion.hbound:=bound_typed;GraphRecursion.hstep:=graph_step;
    GraphRecursion.hunique:=unique;GraphRecursion.induction:=_ |}.
  exact(SourceConstructedClassInduction.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit).
Defined.
Definition recursor:=GeneratedClassRecursorValue.recursor C M H own allBlocks(em_cval middle)envC(passShape q)recs
  g(passReading q)phi base outLevel
  (GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi)
  (GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base)xs.
Theorem recursor_mem:forall u,P.mem C u universe->P.mem C(recursor u)(bound u).
Proof. exact(GraphRecursion.rec_mem_B C M H kit). Qed.
Theorem recursor_equation:forall u e,decoding u e->recursor u=step e(P.graph C recursor(predecessors e)).
Proof.
  intros u e decoded;apply(GraphRecursion.rec_eq C M H kit);[exact(decoding_mem u e decoded)|exact decoded].
Qed.
End Constructed.
End SourceConstructedActualGraph.
Print Assumptions SourceConstructedActualGraph.recursor_mem.
Print Assumptions SourceConstructedActualGraph.recursor_equation.
