(** Constructive ordered installation of actual generated recursors.
    The returned model is a definable value, so subsequent foundation
    stages can use it without extracting data from a Prop existential.
    Minor-step typing and the ordinary elimination regime remain explicit. *)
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
  SourceConstructedRecursorTyping EnvExtend EnvironmentGrowth GrowingReading SourceConstructedNamedRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRecursorModel.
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
Hypothesis steps:forall phi xs,
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  forall u,P.mem C u(GeneratedClassRecursorValue.universe C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs)->
  forall e,GeneratedClassRecursorValue.decoding C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs u e->forall F,
  P.mem C F(P.piSet C M(GeneratedClassRecursorValue.predecessors C M H own allBlocks(em_cval middle)envC(passShape q)recs
    g(passReading q)phi base xs e)(bound phi xs))->P.mem C(step phi xs e F)(bound phi xs u).
Hypothesis regime:forall phi,Level_eval phi(genElim g)=0 \/Level_eval phi(InductiveBlocks.bs_resSort(passShape q))<>0.
Definition info c(entry:ConstantVal*(TargetMajor*list Expr)):=
  CIRec(fst entry)(InductiveBlocks.majorIdxAt(passShape q)c)(InductiveBlocks.rulePrefixAt(passShape q)c)
    (tgtStoredRules(Env_find envC)(fst entry)(InductiveBlocks.rulePrefixAt(passShape q)c)(fst(snd entry))(snd(snd entry))).
Local Definition install_after:=SourceConstructedNamedRecursor.install_after C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime.
Local Definition growth_after:=SourceConstructedNamedRecursor.growth_after C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime.
Local Definition assigned_after:=SourceConstructedNamedRecursor.assigned_after C M H env old prior mode fuel sourceNp decl raw q out result
  shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts base steps regime.
Definition Fresh env'(entries:list(ConstantVal*(TargetMajor*list Expr))):=
  NoDup(map(fun entry=>cv_name(fst entry))entries) /\
  forall entry,In entry entries->Env_find env'(cv_name(fst entry))=None.
Lemma fresh_tail:forall env' c entry entries,Fresh env'(entry::entries)->
  Fresh(mkEnv(info c entry::env_consts env')(env_tables env'))entries.
Proof.
  intros env' c entry entries[unique fresh];apply NoDup_cons_iff in unique as[absent unique];split;[exact unique|].
  intros e inside;assert(different:Name_eqb(cv_name(fst entry))(cv_name(fst e))=false).
  { apply Name_eqb_neq;intro same;apply absent;rewrite same.
    exact(in_map(fun e:ConstantVal*(TargetMajor*list Expr)=>cv_name(fst e))entries e inside). }
  change((if Name_eqb(cv_name(fst entry))(cv_name(fst e))then Some(info c entry)else Env_find env'(cv_name(fst e)))=None).
  rewrite different;apply fresh;right;exact inside.
Qed.
Lemma freshness:Fresh envC recs.
Proof.
  split.
  - pose proof(proj1(proj2(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _
      (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
      (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))))as names.
    rewrite map_map in names;rewrite names.
    exact(RecursorBatchFacts.pins_unique _ _(SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)).
  - intros[cv[major rhss]]inside;apply In_nth_error in inside as[c row].
    exact(proj1(proj1(SourceConstructedRecursorDeclarations.checked C M H env old mode fuel decl raw q out result verified
      nested block recs g pre gens facts c cv major rhss row))).
Qed.
Definition Result env'(model':EnvModel env')start entries:=
  {final:EnvModel(consBlockRecsT(Env_find envC)(passShape q)start entries env')|
    EnvironmentGrowth.Grows env'(em_cval model')(consBlockRecsT(Env_find envC)(passShape q)start entries env')(em_cval final) /\
    forall i entry,nth_error entries i=Some entry->
      Env_find(consBlockRecsT(Env_find envC)(passShape q)start entries env')(cv_name(fst entry))=Some(info(start+i)entry) /\
      forall phi,em_cval final(cv_name(fst entry))phi=value phi(start+i)}.
Definition install_tail:forall entries start env'(model':EnvModel env'),
  EnvironmentGrowth.Grows envC(em_cval middle)env'(em_cval model')->Fresh env' entries->
  (forall i entry,nth_error entries i=Some entry->nth_error recs(start+i)=Some entry)->Result env' model' start entries.
Proof.
  induction entries as[|[cv[major rhss]]entries ih];intros start env' model' growth fresh aligned.
  - exists model';split;[constructor|intros[|i]entry selected;discriminate].
  - assert(row:nth_error recs start=Some(cv,(major,rhss))).
    { replace start with(start+0)by lia;apply(aligned 0);reflexivity. }
    assert(newName:Env_find env'(cv_name cv)=None)by(apply(proj2 fresh(cv,(major,rhss)));left;reflexivity).
    set(next:=install_after start(cv,(major,rhss))row env' model' growth newName).
    pose proof(growth_after start(cv,(major,rhss))row env' model' growth newName)as nextGrowth.
    assert(remaining:forall i entry,nth_error entries i=Some entry->nth_error recs(S start+i)=Some entry).
    { intros i entry selected;replace(S start+i)with(start+S i)by lia;apply(aligned(S i)entry);exact selected. }
    destruct(ih(S start)_ next(EnvironmentGrowth.grows_trans growth nextGrowth)
      (fresh_tail env' start(cv,(major,rhss))entries fresh)remaining)as[final[tailGrowth tailValues]].
    exists final;split;[exact(EnvironmentGrowth.grows_trans nextGrowth tailGrowth)|].
    intros[|i]entry selected.
    + cbn[nth_error]in selected;inversion selected;subst entry;replace(start+0)with start by lia.
      pose proof(Env_find_prepend_same env'(info start(cv,(major,rhss))))as found.
      destruct(EnvironmentGrowth.grows_find_value tailGrowth _ found)as[lookup equal];split;[exact lookup|].
      intro phi;change(em_cval final(cv_name cv)phi=value phi start).
      specialize(equal phi);change(em_cval final(cv_name cv)phi=em_cval next(cv_name cv)phi)in equal.
      unfold ST in equal|-*;rewrite equal.
      exact(assigned_after start(cv,(major,rhss))row env' model' growth newName phi).
    + replace(start+S i)with(S start+i)by lia;exact(tailValues i entry selected).
Defined.
Definition installed:Result envC middle 0 recs.
Proof. apply install_tail;[constructor|exact freshness|intros;assumption]. Defined.
Definition finalEnv:=consBlockRecsT(Env_find envC)(passShape q)0 recs envC.
Definition model:EnvModel finalEnv:=proj1_sig installed.
Theorem growth:EnvironmentGrowth.Grows envC(em_cval middle)finalEnv(em_cval model).
Proof. exact(proj1(proj2_sig installed)). Qed.
Theorem entries:forall c entry,nth_error recs c=Some entry->
  Env_find finalEnv(cv_name(fst entry))=Some(info c entry) /\
  forall phi,em_cval model(cv_name(fst entry))phi=value phi c.
Proof. exact(proj2(proj2_sig installed)). Qed.
End Constructed.
End SourceConstructedRecursorModel.
Print Assumptions SourceConstructedRecursorModel.model.
Print Assumptions SourceConstructedRecursorModel.entries.
