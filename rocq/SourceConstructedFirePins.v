(** The actual earlier pin checks and reflected parameter context make
    every auxiliary class argument denoted in the full constructor prefix. *)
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
From ConLeche Require Import SourceConstructedPinDenotation SourceNestedPins SourceComparisonValues
  SourceConstructedGeneratedFrame SourceConstructedClassContext StoredClassPinLevels RecursorBatchFacts
  GeneratedMajorReading IotaExecution FlatPosMono.
From ConLeche Require Import SourceConstructedNestedPins NestedFireComparands StoredRuleOrigins.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedFirePins.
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
Theorem checked:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds envC(em_cval middle)next(em_cval nextModel)->
  forall theta c cv major rhss rule us dep gamma rho base args ctorLps,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=None->
  In rule(tgtStoredRules(Env_find envC)cv(InductiveBlocks.rulePrefixAt(passShape q)c)major rhss)->
  InductiveBlocks.rulePrefixAt(passShape q)c<=length args->
  length us=length(cv_lparams cv)->length gamma=dep->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)args->
  let phi:=Level_substFn theta(cv_lparams cv)us in
  let read:=fun a=>interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep a)in
  let xs:=map read(firstn(InductiveBlocks.rulePrefixAt(passShape q)c)args)in
  let pins:=snd(IotaExecution.recFireComparands rule(cv_lparams cv)us ctorLps args(InductiveBlocks.rulePrefixAt(passShape q)c))in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)pins /\
  HoleMonotonicity.consList(map read pins)base=
    SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c.
Proof.
  intros next nextModel extension theta c cv major rhss rule us dep gamma rho base args ctorLps
    row outside member enough arity depth ready phi read xs pins fit.
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ member)
    as(j&ctor&nf&rhs&ruleAt&ctorAt&rhsAt&name&fields&params&body&fire).
  rewrite outside in fire.
  unfold pins;rewrite(NestedFireComparands.pins rule major _ args(cv_lparams cv)us ctorLps fire enough).
  exact(SourceConstructedNestedPins.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts next nextModel extension theta c cv major rhss us dep gamma rho base
    (firstn(InductiveBlocks.rulePrefixAt(passShape q)c)args)row outside
    ltac:(rewrite length_firstn,Nat.min_l by exact enough;reflexivity)arity depth
    (SourceComparisonValues.first next nextModel theta dep gamma rho args _ ready)fit).
Qed.
End Constructed.
End SourceConstructedFirePins.
Print Assumptions SourceConstructedFirePins.checked.
