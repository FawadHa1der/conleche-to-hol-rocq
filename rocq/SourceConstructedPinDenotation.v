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
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedPinDenotation.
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
Theorem checked:forall phi base xs c,c<length recs->
  majorMember(SourceTargetClasses.major recs c)=None->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  Forall(fun a=>WellDenoted(em_cval middle)envC phi(HoleMonotonicity.consList xs base)
    (OpenTyping.readAt(length xs)a))(majorArgs(SourceTargetClasses.major recs c)).
Proof.
  intros phi base xs c cb outside fit.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as contextRun.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed contextRun)as paramsEqual.
  pose proof facts as actual;rewrite paramsEqual in actual.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)as[names[lps[number[count holeRun]]]].
  assert(parameterCount:length(ctxParams ctx)=InductiveBlocks.bs_nP(passShape q))by(rewrite count,number;reflexivity).
  destruct(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta phi nested(passTable q)(passReading q)(passClasses q)(passFormers q)
    block recs g pre gens base xs actual fit)as[enough[bound[closed rootSat]]].
  rewrite SourceStackBindings.empty in rootSat.
  pose proof(SourceRootParameterContext.checked C M H TupleExt(passEnv q)envC(em_cval first)(em_cval middle)phi ctx holes
    base xs(proj1(BlockHoleFacts.nestHoles_vars _ _ holeRun))
    (SourceConstructedContextReflection.root_reflection C M H env old prior mode fuel decl raw q out result phi)rootSat)as parameterSat.
  assert(parameterBound:SourceOpenBindings.Bound(ctxParams ctx)).
  { exact(NestedStoredHoleContext.parameters_bound C M H env old mode fuel decl raw q out result
      (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old
        (SourceSignedFoundation.stored C M H env old prior)))verified). }
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classRun;rewrite paramsEqual in classRun.
  pose proof(SourceReflectedClassParameters.inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    parameterBound parameterCount classRun actual c cb)as inputs.
  assert(oldSat:Sat(em_cval first)(passEnv q)phi(SourceVariableBindings.ContextOf(ctxParams ctx))
    (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP(passShape q))xs)base)).
  { unfold SourceRootValuation.parameters in parameterSat;rewrite number in parameterSat;exact parameterSat. }
  pose proof(SourceClassPinDenotation.prefix(passEnv q)first phi(CoreKnot.opsAt mode fuel)
    (SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode fuel verified))
    (passShape q)(ctxParams ctx)(SourceTargetClasses.major recs c)base xs parameterCount inputs outside
    ltac:(rewrite <-number;exact enough)oldSat)as denoted.
  apply Forall_forall;intros a member.
  exact(proj2(SourceModelExtension.denotation(passEnv q)(em_cval first)envC(em_cval middle)
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
    _ phi _(proj1(Forall_forall _ _)denoted a member))).
Qed.
End Constructed.
End SourceConstructedPinDenotation.
Print Assumptions SourceConstructedPinDenotation.checked.
