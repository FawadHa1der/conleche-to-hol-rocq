(** Evaluating an actual class key at any prefix depth above its block
    parameters yields the canonical stored frame. This covers motive
    binders and the complete recursor prefix with one proof. *)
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
  SourceConstructedClassContext SourceTargetKeyFrame PrefixParameterValues GeneratedMajorReading SourceFrame FlatPosMono OpenTyping SourceReturnedOwnMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedGeneratedFrame.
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
Theorem checked:forall phi base xs c target dep,c<length recs->
  HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  nth_error(readClasses(passReading q))c=Some target->
  InductiveBlocks.bs_nP(passShape q)<=dep->dep<=length xs->
  (forall a,In a(majorArgs(nth target(genClasses g)defaultMajor))->Scoped dep a) /\
  SourceCanonicalClasses.frame C M H(em_cval middle)envC(passShape q)recs phi base xs c=
    HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H(em_cval middle)envC phi g target dep
      (HoleMonotonicity.consList(firstn dep xs)base))base.
Proof.
  intros phi base xs c target dep cb fit targetAt lower upper.
  destruct(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)
    as[enough[size[prefix[openers[bound[parameterSat closedParams]]]]]].
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed context)as params.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[lps[np[len more]]]].
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
    as[other[otherBound[otherAt[major[inClass memberTarget]]]]].
  rewrite targetAt in otherAt;inversion otherAt;subst other.
  pose proof facts as actual;rewrite params in actual.
  rewrite params in classes.
  pose proof(SourceReflectedClassParameters.inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    bound ltac:(rewrite len,np;reflexivity)classes actual c cb)as inputs.
  pose proof(proj1(proj2(proj2 inputs)))as frames.
  split.
  - intros a inside;rewrite <-major in inside.
    destruct(proj1(Forall_forall _ _)frames a inside)as[range[closed leaves]].
    split;[pose proof(SourceFrame.wscoped_range _ _ range);lia|exact closed].
  - destruct(majorMember(SourceTargetClasses.major recs c))as[k|]eqn:ownMajor.
    + destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes actual c k cb ownMajor)
        as[memberBound[memberAt metadata]].
      destruct(metadata k ownMajor)as[name[levels[arguments rest]]].
      assert(args:majorArgs(nth target(genClasses g)defaultMajor)=genParams g).
      { rewrite <-major,arguments,(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual).
        rewrite <-np,<-len,firstn_all;reflexivity. }
      assert(parameterCount:length(genParams g)=genNumParams g).
      { rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual),
          (SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual),len,np;reflexivity. }
      pose proof(PrefixParameterValues.parameters C M H(em_cval middle)envC phi g target dep parameterCount args
        ltac:(intros i e selected;rewrite(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual)in selected;
          destruct(bound i e selected)as[ty[equal rest']];exists ty;exact equal)
        xs base ltac:(rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual);exact lower)upper)as values.
      rewrite values,(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual).
      unfold SourceCanonicalClasses.frame,SourceTargetClasses.frame;rewrite ownMajor;reflexivity.
    + unfold SourceCanonicalClasses.frame.
      rewrite(SourceTargetKeyFrame.outside C M H(em_cval middle)envC phi base TupleExt(passShape q)recs c xs
        size ltac:(rewrite <-np;exact enough)ownMajor frames).
      apply(f_equal(fun values=>HoleMonotonicity.consList values base));unfold GeneratedMajorReading.parameterValues;rewrite <-major.
      apply map_ext_in;intros e inside.
      assert(short:length(firstn dep xs)=dep)by(rewrite length_firstn,Nat.min_l by exact upper;reflexivity).
      pose proof(SourceTargetKeyFrame.prefix_read C M H(em_cval middle)envC phi base e
        (InductiveBlocks.bs_nP(passShape q))(firstn dep xs)ltac:(rewrite short;exact lower)
        (proj1(Forall_forall _ _)frames e inside))as reading.
      rewrite short,firstn_firstn,Nat.min_l in reading by exact lower.
      symmetry;exact reading.
Qed.
End Constructed.
End SourceConstructedGeneratedFrame.
Print Assumptions SourceConstructedGeneratedFrame.checked.
