(** Single named installation of the actual generated recursor value.
    Typing and universe congruence follow from accepted source checks,
    including the singleton large-elimination branch. *)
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
  GeneratedMotiveReading RecursiveHypothesis TupleTower SourceClassPoint StoredClassFamily OpenSyntaxFacts SourceConstructedGeneratedReading
  GeneratedCheckedSignature GeneratedClassMinor GeneratedClassRecursorValue StoredIndexProjection
  RecursorBatchFacts ClassFieldBounds MotiveSlotFacts RecursiveSlotModel GeneratedCallData GeneratedPrefixClosed GeneratedClassMinorLevels SourceConstructedCurriedLevelValue SourceConstructedRecursorValue SourceConstructedClassBound
  SourceConstructedCurriedGraph SourceConstructedCurriedType SourceConstructedRecursorDeclarations
  SourceConstructedRecursorTyping EnvExtend EnvironmentGrowth GrowingReading.
From ConLeche Require Import SourceConstructedActualRecursorTyping.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedActualNamedRecursor.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck OpenTyping FlatPositivityMono.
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
Variable base:nat->V.
Local Abbreviation value:=(SourceConstructedRecursorValue.value C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta recs g pre base).
Local Abbreviation bound phi:=(GeneratedClassMinor.boundAt C M H own allBlocks envC(passShape q)recs g(passReading q)phi).
Local Abbreviation step phi:=(GeneratedClassMinor.stepAt C M H own allBlocks(em_cval middle)envC(passShape q)recs g(passReading q)phi base).
Definition info c(entry:ConstantVal*(TargetMajor*list Expr)):=
  CIRec(fst entry)(InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)
    (tgtStoredRules(Env_find envC)(fst entry)(InductiveBlocks.rulePrefixAt(passShape q)c)(fst(snd entry))(snd(snd entry))).
Definition install_after c entry(row:nth_error recs c=Some entry)env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows envC(em_cval middle)env'(em_cval model'))
  (fresh:Env_find env'(cv_name(fst entry))=None):
  EnvModel(mkEnv(info c entry::env_consts env')(env_tables env')).
Proof.
  destruct entry as[cv[major rhss]].
  pose proof(proj1(SourceConstructedRecursorDeclarations.checked C M H env old mode fuel decl raw q out result verified
    nested block recs g pre gens facts c cv major rhss row))as constant.
  apply(extend_EnvModel_general env' model'(info c(cv,(major,rhss)))(fun phi=>value phi c)fresh).
  - intros phi psi equal;apply(SourceConstructedRecursorValue.congruent C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base phi psi equal c).
    apply nth_error_Some;rewrite row;discriminate.
  - intros phi rho;change(WellDenoted(em_cval model')env' phi rho(cv_type cv) /\
      IsTy(interp(em_cval model')env' phi rho(cv_type cv)) /\
      value phi c ∈ˢ interp(em_cval model')env' phi rho(cv_type cv)).
    destruct(proj2(SourceConstructedRecursorDeclarations.checked C M H env old mode fuel decl raw q out result verified
      nested block recs g pre gens facts c cv major rhss row)phi rho)as[denoted typed].
    destruct(GrowingReading.typed envC(em_cval middle)env'(em_cval model')growth phi(cv_type cv)rho denoted)as[equal denoted'].
    split;[exact denoted'|].
    unfold ST in equal|-*;rewrite equal;split;[exact typed|].
    exact(SourceConstructedActualRecursorTyping.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base phi rho c cv major rhss row).
  - intros v body;discriminate.
  - intro name;change(cv_name cv=falseName)in name;exfalso.
    pose proof(proj1(proj2 constant))as reserved;rewrite name in reserved;vm_compute in reserved;discriminate.
  - intro name;change(cv_name cv=emptyName)in name;exfalso.
    pose proof(proj1(proj2 constant))as reserved;rewrite name in reserved;vm_compute in reserved;discriminate.
  - intro name;change(cv_name cv=eqName)in name;exfalso.
    pose proof(proj1(proj2 constant))as reserved;rewrite name in reserved;vm_compute in reserved;discriminate.
Defined.
Theorem growth_after:forall c entry row env' model' growth fresh,
  EnvironmentGrowth.Grows env'(em_cval model')(mkEnv(info c entry::env_consts env')(env_tables env'))
    (em_cval(install_after c entry row env' model' growth fresh)).
Proof.
  intros c[cv[major rhss]]row env' model' growth fresh;apply EnvironmentGrowth.grows_step;[constructor|exact fresh].
Qed.
Theorem assigned_after:forall c entry row env' model' growth fresh phi,
  em_cval(install_after c entry row env' model' growth fresh)(cv_name(fst entry))phi=value phi c.
Proof.
  intros c[cv[major rhss]]row env' model' growth fresh phi.
  change(extend_cval(em_cval model')(cv_name cv)(fun psi=>value psi c)(cv_name cv)phi=value phi c).
  exact(extend_cval_same(em_cval model')(cv_name cv)(fun psi=>value psi c)phi).
Qed.
End Constructed.
End SourceConstructedActualNamedRecursor.
Print Assumptions SourceConstructedActualNamedRecursor.install_after.
Print Assumptions SourceConstructedActualNamedRecursor.assigned_after.
