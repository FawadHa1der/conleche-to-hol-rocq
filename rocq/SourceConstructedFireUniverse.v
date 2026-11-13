(** Actual auxiliary firing checks determine the constructor universe
    valuation of the selected stored family. *)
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedFireUniverse.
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
Theorem checked:forall theta c cv major rhss j rule ctor nf us ctorUs next runmode runops dep args margs base xs,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=None->
  nth_error(majorCtors major)j=Some(ctor,nf)->
  nth_error(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)j=Some rule->
  length us=length(cv_lparams cv)->verifiedChecks runmode=true->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams ctor)args(InductiveBlocks.rulePrefixAt(passShape q)c)))=true->
  IotaExecution.fireCheck runmode runops next dep cv(InductiveBlocks.majorIdxAt(passShape q)c)
    (InductiveBlocks.rulePrefixAt(passShape q)c)rule ctor us ctorUs args margs=ret true->
  HoleMonotonicity.SpineFit(em_cval middle)envC(Level_substFn theta(cv_lparams cv)us)base
    (FlatTelescopeAccessibility.readFields 0 pre)xs->
  forall n,In n(cv_lparams ctor)->Level_substFn theta(cv_lparams ctor)ctorUs n=
    SourceCanonicalClasses.levels envC recs(Level_substFn theta(cv_lparams cv)us)c n.
Proof.
  intros theta c cv major rhss j rule ctor nf us ctorUs next runmode runops dep args margs base xs
    row outside ctorAt ruleAt arity runVerified case3 fire fit n member.
  pose(phi:=Level_substFn theta(cv_lparams cv)us).
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  destruct(StoredRuleOrigins.indexed _ _ _ _ _ _ _ ruleAt)as[other[fields[rhs[_[_[_[_[_[_ kind]]]]]]]]].
  rewrite outside in kind.
  destruct(StoredClassPinLevels.checked _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[declared _].
  destruct(SourceConstructedConstructorEntry.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j ctor nf cb
    ltac:(rewrite selected;exact ctorAt))as[entry params].
  destruct(SourceConstructedClassReading.stored C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts c cb)as[recorded bounded].
  destruct(SourceConstructedGeneratedSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[target[former[caps[targetAt[majorAt[found[name[targetArity[parameterCount[indices[formerType levels]]]]]]]]]]].
  destruct(StoredConstructorReading.common_levels C M H _ envC _ j ctor _ nf entry _ bounded)
    as[former'[caps'[found' common]]].
  rewrite found in found';inversion found';subst former' caps'.
  assert(ctorArity:length(majorLevels major)=length(cv_lparams ctor))by(rewrite <-common,<-selected;exact targetArity).
  pose proof(NestedFireUniverse.checked runmode runops next dep cv(InductiveBlocks.majorIdxAt(passShape q)c)
    (InductiveBlocks.rulePrefixAt(passShape q)c)rule ctor us ctorUs args margs(majorLevels major)
    (map(abstractPrefix(InductiveBlocks.rulePrefixAt(passShape q)c)0)(majorArgs major))
    runVerified kind case3 fire arity ctorArity declared theta n member)as agrees.
  rewrite agrees;fold phi.
  rewrite <-common,<-selected;exact(levels n).
Qed.
End Constructed.
End SourceConstructedFireUniverse.
Print Assumptions SourceConstructedFireUniverse.checked.
