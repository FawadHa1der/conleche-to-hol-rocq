(** Actual returned classes share the accepted block result universe.
    Outside classes use the executed universe checks at their actual
    level arguments; own classes use the constructed context sort. *)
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
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator CtorReturn FieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassUniverse.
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
Theorem outside:forall phi base xs c,c<length recs->
  majorMember(SourceTargetClasses.major recs c)=None->length xs=InductiveBlocks.rulePrefixAt(passShape q)c->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  StoredLfpDatum.level(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)=Level_eval phi(InductiveBlocks.bs_resSort(passShape q)).
Proof.
  intros phi base xs c cb outside size fit.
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
  destruct(SourceReflectedClassParameters.realized C M H(passEnv q)first envC(em_cval middle)ctx phi mode signed
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
    ltac:(intros f;exact(SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    TupleExt(passShape q)(ctxParams ctx)recs c xs base fuel names parameterCount inputs outside size
    ltac:(rewrite <-number;exact enough)oldSat)
    as[datum[cv[caps[selected[matched[found[arity[satisfied universe]]]]]]]].
  assert(sameDatum:SourceCanonicalClasses.datum own allBlocks envC recs c=datum).
  { unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite outside.
    change(SourceNodeList.selected own allBlocks envC(majorInd(SourceTargetClasses.major recs c))=datum).
    rewrite(SourceConstructedFullContext.selection C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta).
    rewrite <-(SourceConstructedNodeData.selection C M H env old prior mode fuel decl raw q out result own _).
    unfold SourceNodeList.selected;rewrite selected;reflexivity. }
  pose proof(SourceModelExtension.lookup _ _ _ _
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)_ _ found)as currentFound.
  change(Env_find envC(majorInd(SourceTargetClasses.major recs c))=Some(CIInd cv caps))in currentFound.
  rewrite sameDatum;unfold SourceCanonicalClasses.levels,SourceTargetClasses.levels;rewrite outside.
  unfold SourceCanonicalClasses.outsideCv;rewrite currentFound;exact universe.
Qed.
Theorem checked:forall phi base xs c,c<length recs->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  StoredLfpDatum.level(SourceCanonicalClasses.datum own allBlocks envC recs c)
    (SourceCanonicalClasses.levels envC recs phi c)=Level_eval phi(InductiveBlocks.bs_resSort(passShape q)).
Proof.
  intros phi base xs c cb fit.
  destruct(majorMember(SourceTargetClasses.major recs c))as[m|]eqn:ownMajor.
  - unfold SourceCanonicalClasses.datum,SourceTargetClasses.datum,SourceCanonicalClasses.levels,SourceTargetClasses.levels.
    rewrite ownMajor;change(Level_eval phi(ctxSort ctx)=Level_eval phi(InductiveBlocks.bs_resSort(passShape q))).
    pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
    unfold blockNestCtx in context;apply bind_ok in context as[cv[found context]];
      apply bind_ok in context as[[ps tail][opened context]];apply bind_ok in context as[hs[holeRun context]].
    inversion context;reflexivity.
  - apply(outside phi base xs c cb ownMajor);[|exact fit].
    pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit)as count.
    rewrite ConstructorFieldInvariants.readFields_length in count.
    rewrite(proj1(SourceConstructedGenerator.prefix C M H env old prior mode fuel decl raw q out result
      nested block recs g pre gens facts c cb));exact count.
Qed.
End Constructed.
End SourceConstructedClassUniverse.
Print Assumptions SourceConstructedClassUniverse.checked.
