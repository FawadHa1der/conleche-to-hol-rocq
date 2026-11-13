(** Actual auxiliary non-K, non-case-three execution forces the selected
    stored family, and therefore the accepted block, into a positive universe. *)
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
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc.
From ConLeche Require Import SourceClassPinDenotation OpenTyping SourceClaims.
From ConLeche Require Import SourceConstructedConstructorEntry SourceConstructedConstructorSpecialization
  SourceConstructedClassReading SourceConstructedGeneratedSelection StoredClassPinLevels StoredRuleOrigins
  StoredConstructorReading NestedFireUniverse IotaExecution.
From ConLeche Require Import StoredCapabilitySyntax NestedNeverPropUniverse ContainerConstructorResult
  CheckedRuleK SourceConstructedClassUniverse NestedContextReindex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedAuxUniverse.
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
Hypothesis capabilities:StoredCapabilitySyntax.Coverage envC allBlocks.
Theorem positive:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds envC(em_cval middle)next(em_cval nextModel)->
  forall theta c cv major rhss rule actor anp anf us args base xs,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=None->
  In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  Env_find next(rr_ctor rule)=Some(CICtor actor anp anf)->
  length us=length(cv_lparams cv)->rr_k rule=false->
  IotaExecution.iotaCase3 next rule actor
    (fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams actor)args(InductiveBlocks.rulePrefixAt(passShape q)c)))=false->
  HoleMonotonicity.SpineFit(em_cval middle)envC(Level_substFn theta(cv_lparams cv)us)base
    (FlatTelescopeAccessibility.readFields 0 pre)xs->
  Level_eval(Level_substFn theta(cv_lparams cv)us)(InductiveBlocks.bs_resSort(passShape q))<>0.
Proof.
  intros next nextModel growth theta c cv major rhss rule actor anp anf us args base xs
    row outside member actorFound arity nonK noCase fit.
  pose(phi:=Level_substFn theta(cv_lparams cv)us).
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ member)
    as(j&ctor&nf&rhs&ruleAt&ctorAt&rhsAt&ctorName&fields&params&body&fire).
  rewrite outside in fire.
  pose(datum:=SourceCanonicalClasses.datum own allBlocks envC recs c).
  pose(cm:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c).
  pose(psi:=SourceCanonicalClasses.levels envC recs phi c).
  destruct(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  fold datum cm in recorded,bounded.
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[target[former[caps[targetAt[majorAt[found[name[targetArity[parameterCount[indices[formerType levels]]]]]]]]]]].
  fold datum cm in found,name;rewrite selected in name,targetArity,levels.
  pose proof(proj1(SourceConstructedConstructorEntry.container C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c cb))as container.
  rewrite selected in container.
  destruct(ContainerConstructorResult.checked envC(NestedContextReindex.withFind ctx(Env_find envC))
    ltac:(intro n;reflexivity)(majorInd major)(majorNumParams major)(majorCtors major)container ctor nf
    (nth_error_In _ _ ctorAt))as[cp[rawFields[leaf[rawLevels[lookup[strip head]]]]]].
  pose proof(SourceModelExtension.lookup _ _ _ _ growth _ _ lookup)as futureCtor.
  rewrite <-ctorName,actorFound in futureCtor;inversion futureCtor;subst actor anp anf.
  assert(resultHead:getAppFn(IotaExecution.piResult(cv_type ctor))=EConst(StoredLfpDatum.member datum cm)rawLevels).
  { rewrite(CheckedRuleK.strip_result _ _ _ _ strip),(CheckedRuleK.result_head _ _ _ head),name;exact head. }
  destruct(StoredClassPinLevels.checked _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[declared _].
  assert(positive:StoredLfpDatum.level datum psi<>0).
  { exact(NestedNeverPropUniverse.positive V next datum cm former caps
      (StoredCapabilitySyntax.extension envC next(SourceModelExtension.lookup _ _ _ _ growth)datum(capabilities datum recorded))
      bounded(SourceModelExtension.lookup _ _ _ _ growth _ _ found)
      rule ctor rawLevels(majorLevels major)
      (map(abstractPrefix(InductiveBlocks.rulePrefixAt(passShape q)c)0)(majorArgs major))
      (cv_lparams cv)us(cv_lparams ctor)args(InductiveBlocks.rulePrefixAt(passShape q)c)theta psi
      resultHead fire nonK noCase arity targetArity declared ltac:(intros n inside;symmetry;exact(levels n))). }
  unfold datum,psi in positive.
  rewrite(SourceConstructedClassUniverse.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)in positive.
  exact positive.
Qed.
End Constructed.
End SourceConstructedAuxUniverse.
Print Assumptions SourceConstructedAuxUniverse.positive.
