(** Actual returned prefix fits provide all parameter-context and shape
    premises for class comparison at the shorter original opener depth. *)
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
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator GeneratedPrefixClosed CtorReturn FieldInvariants SourceNodeValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedClassContext.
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
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  ctxNumParams ctx<=length xs /\length xs=InductiveBlocks.rulePrefixAt(passShape q)c /\
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(SourceTargetClasses.prefixDomains(passShape q)recs c)xs /\
  majorOpeners(SourceTargetClasses.major recs c)=ctxParams ctx /\SourceOpenBindings.Bound(ctxParams ctx) /\
  Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf(ctxParams ctx))
    (HoleMonotonicity.consList(firstn(length(ctxParams ctx))xs)base) /\
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Proof.
  intros phi base xs c cb fit.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed context)as paramsEqual.
  pose proof facts as actual;rewrite paramsEqual in actual.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[lps[number[count holeRun]]]].
  destruct(SourceConstructedPrefixContext.returned C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta phi nested(passTable q)(passReading q)(passClasses q)(passFormers q)
    block recs g pre gens base xs actual fit)as[enough[bound[closed rootSat]]].
  rewrite SourceStackBindings.empty in rootSat.
  pose proof(SourceRootParameterContext.checked C M H TupleExt envC envC(em_cval middle)(em_cval middle)phi ctx holes
    base xs(proj1(BlockHoleFacts.nestHoles_vars _ _ holeRun))(fun rho h=>h)rootSat)as parameterSat.
  destruct(SourceConstructedGenerator.prefix C M H env old prior mode fuel decl raw q out result
    nested block recs g pre gens facts c cb)as[prefixWidth prefixDomains].
  split;[exact enough|split].
  - rewrite prefixWidth,(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ fit),
      ConstructorFieldInvariants.readFields_length;reflexivity.
  - split;[rewrite prefixDomains;exact fit|split].
    + exact(SourceConstructedGenerator.openers C M H env old mode fuel decl raw q out result
        nested block recs g pre gens facts c cb).
    + split.
      * exact(NestedStoredHoleContext.parameters_bound C M H env old mode fuel decl raw q out result
          (SourceFoundation.semantic C M H env old(SourceStoredFoundation.foundation C M H env old
            (SourceSignedFoundation.stored C M H env old prior)))verified).
      * split.
        -- rewrite count;exact parameterSat.
        -- apply Forall_forall;intros e inside.
           exact(BlockHoleFacts.blockNestCtx_images_closed _ _ _ _ _ context e(in_or_app _ _ _ (or_introl inside))).
Qed.
End Constructed.
End SourceConstructedClassContext.
Print Assumptions SourceConstructedClassContext.checked.
