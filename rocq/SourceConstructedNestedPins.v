(** The actual earlier pin checks and reflected parameter context make
    every auxiliary class argument denoted in the full constructor prefix. *)
From Stdlib Require Import Lists.List.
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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedNestedPins.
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
  forall theta c cv major rhss us dep gamma rho base args,
  nth_error recs c=Some(cv,(major,rhss))->majorMember major=None->
  length args=InductiveBlocks.rulePrefixAt(passShape q)c->
  length us=length(cv_lparams cv)->length gamma=dep->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)args->
  let phi:=Level_substFn theta(cv_lparams cv)us in
  let read:=fun a=>interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep a)in
  let xs:=map read args in
  let pins:=map(fun e=>IotaExecution.instSpine args(length args-1)
    (instantiateLevels(cv_lparams cv)us(abstractPrefix(length args)0 e)))(majorArgs major)in
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  Forall(SourceComparisonValues.Ready next nextModel theta dep gamma rho)pins /\
  HoleMonotonicity.consList(map read pins)base=
    SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c.
Proof.
  intros next nextModel extension theta c cv major rhss us dep gamma rho base args row outside size arity depth ready phi read xs pins fit.
  assert(cb:c<length recs)by(apply nth_error_Some;rewrite row;discriminate).
  assert(selected:SourceTargetClasses.major recs c=major).
  { unfold SourceTargetClasses.major;rewrite(nth_error_nth _ _ SourceTargetClasses.defaultRow row);reflexivity. }
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)
    as[target[cvAt[targetAt[majorAt ruleRun]]]].
  destruct(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[enough[width rest]].
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context))))as number.
  destruct(SourceConstructedGeneratedFrame.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target(length xs)
    cb fit targetAt ltac:(rewrite <-number;exact enough)ltac:(reflexivity))as[scoped frame].
  rewrite <-majorAt in scoped;unfold GeneratedMajorReading.parameterValues in frame;
    rewrite <-majorAt,firstn_all in frame.
  destruct(StoredClassPinLevels.checked _ _ _ _ _ _ _ _ _ _ _
    (SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)c cv major rhss row)as[levels declared].
  pose proof(SourceConstructedPinDenotation.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb
    ltac:(rewrite selected;exact outside)fit)as denoted.
  rewrite selected in denoted.
  assert(count:length xs=length args)by(unfold xs;apply length_map).
  assert(scope:Forall(fun e=>fvarRange e<=length args /\ bvarBound e=0 /\
    allLevelParamsDefined(cv_lparams cv)(OpenTyping.readAt(length args)e)=true)(majorArgs major)).
  { apply Forall_forall;intros e member;destruct(scoped e member)as[range bound].
    rewrite count in range;exact(conj range(conj bound(proj1(Forall_forall _ _)(declared(length args))e member))). }
  rewrite count in denoted,frame.
  destruct(SourceNestedPins.checked envC middle next nextModel extension theta(cv_lparams cv)us dep gamma rho base args
    (majorArgs major)depth arity scope ready denoted)as[pinReady values].
  split;[exact pinReady|].
  etransitivity;[exact(f_equal(fun ys=>HoleMonotonicity.consList ys base)values)|exact(eq_sym frame)].
Qed.
End Constructed.
End SourceConstructedNestedPins.
Print Assumptions SourceConstructedNestedPins.checked.
