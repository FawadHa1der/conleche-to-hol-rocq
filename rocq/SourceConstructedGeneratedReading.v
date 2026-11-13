(** Actual generated index domains, dependent products and named majors
    read the canonical stored family. All metadata, parameter frames and
    universe transport follow from the accepted constructor and recursor runs. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedGeneratedReading.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V)(c target dep:nat)(fvs:list Expr)(major:Expr).
Hypothesis cb:c<length recs.
Hypothesis fit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Hypothesis targetAt:nth_error(readClasses(passReading q))c=Some target.
Hypothesis lower:InductiveBlocks.bs_nP(passShape q)<=dep.
Hypothesis upper:dep<=length xs.
Hypothesis opened:genMajor g target dep=Some(fvs,major).
Local Abbreviation datum:=(SourceCanonicalClasses.datum own allBlocks envC recs c).
Local Abbreviation member:=(SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
Local Abbreviation theta:=(SourceCanonicalClasses.levels envC recs phi c).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c).
Local Abbreviation rho:=(HoleMonotonicity.consList(firstn dep xs)base).
Local Abbreviation ids:=(StoredLfpDatum.indexFields datum member theta).
Local Abbreviation frozen:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation frozenEnv:=(StoredLfpDatum.frozenEnv datum).
Theorem checked:
  (forall ys,HoleMonotonicity.SpineFit(em_cval middle)envC phi rho
      (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys<->
    HoleMonotonicity.SpineFit frozen frozenEnv theta frame ids ys) /\
  (forall tail,RecursiveHypothesis.piArgs C M H(em_cval middle)envC phi rho
      (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))tail=
    RecursiveHypothesis.piArgs C M H frozen frozenEnv theta frame ids tail) /\
  forall ys,HoleMonotonicity.SpineFit frozen frozenEnv theta frame ids ys->
    interp(em_cval middle)envC phi(HoleMonotonicity.consList ys rho)(readAt(dep+length fvs)major)=
    P.app C M(SourceCanonicalClasses.carrier C M H own allBlocks(em_cval middle)envC(passShape q)recs phi base xs c)
      (SourceClassPoint.point C M own allBlocks envC(passShape q)recs phi c ys).
Proof.
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[other[cv[caps[otherAt[majorAt[found[name[arity[params[indexCount[former equal]]]]]]]]]]].
  rewrite targetAt in otherAt;inversion otherAt;subst other.
  destruct(SourceConstructedGeneratedFrame.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target dep cb fit targetAt lower upper)
    as[scopes frameEqual].
  pose proof(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  pose proof(SourceConstructedClassReading.clause C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as clause.
  set(signedCurrent:=SourceConstructedFullContext.signed C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta).
  pose proof(SourceSignedContext.syntax C M H _ _ _ signedCurrent datum recorded)as syntax.
  pose proof(SourceSignedContext.level_syntax C M H _ _ _ signedCurrent datum recorded)as levelSyntax.
  pose proof(SourceSignedContext.levels C M H _ _ _ signedCurrent datum recorded)as levels.
  pose proof(SourceSignedContext.signatures C M H _ _ _ signedCurrent datum recorded)as signature.
  pose proof(SourceConstructedClassReading.parameters C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as parameterSat.
  set(psi:=UniverseCompare.substFn phi(cv_lparams cv)(majorLevels(nth target(genClasses g)defaultMajor))).
  assert(same:forall n,psi n=theta n)by(intro n;unfold psi;rewrite <-majorAt;exact(equal n)).
  assert(frozenValues:forall n a b,(forall k,a k=b k)->frozen n a=frozen n b).
  { intros n a b congruent;exact(StoredLevelSyntax.frozen_values datum a b(levelSyntax a b congruent)n). }
  assert(rawFormer:nth target(genFormerTys g)defaultExpr=
    instantiateLevels(cv_lparams cv)(majorLevels(nth target(genClasses g)defaultMajor))(cv_type cv))
    by(rewrite <-majorAt;exact former).
  assert(parameterCount:length(majorArgs(nth target(genClasses g)defaultMajor))=length(StoredLfpDatum.params datum psi))
    by(rewrite <-majorAt;exact(params psi)).
  assert(indicesCount:majorNumIndices(nth target(genClasses g)defaultMajor)=length(StoredLfpDatum.indexFields datum member psi))
    by(rewrite <-majorAt;exact(indexCount psi)).
  assert(rawFit:forall ys,HoleMonotonicity.SpineFit frozen frozenEnv psi frame(StoredLfpDatum.indexFields datum member psi)ys<->
    HoleMonotonicity.SpineFit frozen frozenEnv theta frame ids ys).
  { intro ys;rewrite(StoredLevelSyntax.index_fields datum psi theta(levelSyntax psi theta same)member).
    exact(StoredUniverseReading.spine C M H datum frozenValues psi theta same _ frame ys). }
  assert(reading:forall ys,HoleMonotonicity.SpineFit(em_cval middle)envC phi rho
      (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys<->
    HoleMonotonicity.SpineFit frozen frozenEnv theta frame ids ys).
  { intro ys;unfold ST.
    rewrite(StoredGeneratedIndexReading.fits C M H envC(em_cval middle)datum clause syntax member cv caps g target dep fvs major
      phi(majorLevels(nth target(genClasses g)defaultMajor))bounded found opened rawFormer parameterCount indicesCount scopes rho base ys),<-frameEqual.
    exact(rawFit ys). }
  split;[exact reading|split].
  - intro tail;etransitivity.
    + apply(StoredGeneratedIndexReading.types C M H envC(em_cval middle)datum clause syntax member cv caps g target dep fvs major
        phi(majorLevels(nth target(genClasses g)defaultMajor))bounded found opened rawFormer parameterCount indicesCount scopes rho base tail tail).
      reflexivity.
    + rewrite <-frameEqual;exact(StoredUniverseProducts.indices C M H datum levelSyntax psi theta same member frame tail).
  - intros ys fitted.
    assert(preserving:StoredLfpDatum.ParameterSat C M H datum psi frame).
    { rewrite frameEqual;apply(StoredParameterLevels.checked C M H datum(em_cval middle)clause signature levelSyntax frozenValues
        member theta psi _ base bounded ltac:(intro n;symmetry;exact(same n))).
      - unfold GeneratedMajorReading.parameterValues;rewrite length_map,<-majorAt;exact(params theta).
      - rewrite <-frameEqual;exact parameterSat. }
    assert(count:length ys=length fvs).
    { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fitted)as size.
      destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ opened)as[rest[leaf[specialized[op rest']]]].
      pose proof(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ op))as lengthFvs.
      rewrite <-majorAt,(indexCount theta)in lengthFvs;exact(eq_trans size(eq_sym lengthFvs)). }
    unfold ST;rewrite(StoredGeneratedMajorReading.reading C M H envC(em_cval middle)datum clause levels
      (@em_cval_congr V ST envC middle)member cv caps g target dep fvs major phi bounded found
      ltac:(rewrite <-majorAt;exact(eq_sym name))ltac:(rewrite <-majorAt;exact arity)opened parameterCount scopes rho base ys
      ltac:(rewrite <-frameEqual;exact preserving)count ltac:(rewrite <-frameEqual;exact(proj2(rawFit ys)fitted))),<-frameEqual.
    fold psi.
    rewrite(StoredUniverseCarrier.carrier C M H datum(em_cval middle)clause levelSyntax frozenValues psi theta same frame
      preserving parameterSat member ltac:(pose proof(StoredLfpDatum.members_first C M H datum(em_cval middle)clause);lia)),
      (StoredLevelSyntax.index_level datum psi theta(levelSyntax psi theta same)member).
    reflexivity.
Qed.
End Constructed.
End SourceConstructedGeneratedReading.
Print Assumptions SourceConstructedGeneratedReading.checked.
