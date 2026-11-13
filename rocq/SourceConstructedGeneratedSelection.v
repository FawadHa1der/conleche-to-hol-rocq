(** Each actual returned row selects the exact stored own or outside
    declaration, arities and generated former instance. Its preserving
    universe assignment agrees pointwise with the canonical class. *)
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
  SourceKnot SourceRecursorWitness SourceModelExtension HoleMono FlatTeleAcc SourceConstructedGenerator
  StoredClassTarget StoredGroupCoordinates StoredClassArity StoredFormerSyntax ClassGeneratedInputs ClassOutsideFacts LevelCompare CtorReturn FieldInvariants
  SourceConstructedOwnSelection SourceConstructedOutsideSelection SourceReturnedClassRows NestedStoredMetadata AcceptedFormerDomains BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedGeneratedSelection.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck.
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
  let d:=SourceCanonicalClasses.datum own allBlocks envC recs c in
  let m:=SourceCanonicalClasses.member own allBlocks envC(passShape q)recs c in
  exists target cv caps,
    nth_error(readClasses(passReading q))c=Some target /\
    SourceTargetClasses.major recs c=nth target(genClasses g)defaultMajor /\
    Env_find envC(StoredLfpDatum.member d m)=Some(CIInd cv caps) /\
    StoredLfpDatum.member d m=majorInd(SourceTargetClasses.major recs c) /\
    length(majorLevels(SourceTargetClasses.major recs c))=length(cv_lparams cv) /\
    (forall psi,length(majorArgs(SourceTargetClasses.major recs c))=length(StoredLfpDatum.params d psi)) /\
    (forall psi,majorNumIndices(SourceTargetClasses.major recs c)=length(StoredLfpDatum.indexFields d m psi)) /\
    nth target(genFormerTys g)defaultExpr=
      instantiateLevels(cv_lparams cv)(majorLevels(SourceTargetClasses.major recs c))(cv_type cv) /\
    forall n,UniverseCompare.substFn phi(cv_lparams cv)(majorLevels(SourceTargetClasses.major recs c))n=
      SourceCanonicalClasses.levels envC recs phi c n.
Proof.
  intros phi base xs c cb fit d m.
  destruct(majorMember(SourceTargetClasses.major recs c))as[k|]eqn:ownMajor.
  - destruct(SourceConstructedOwnSelection.checked C M H env old mode fuel decl raw q out result
      nested block recs g pre gens facts c k cb ownMajor)
      as[target[cv[caps[reading[major[memberAt[member[found[name[levels[args[params[indices[former selected]]]]]]]]]]]]]].
    assert(levelParameters:cv_lparams cv=InductiveBlocks.blockLps(passShape q)).
    { pose proof(NestedStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q out result shape k member)as equal.
      rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV selected)in equal;rewrite equal.
      exact(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ source)))). }
    assert(datum:d=own)by(unfold d,SourceCanonicalClasses.datum,SourceTargetClasses.datum;rewrite ownMajor;reflexivity).
    assert(which:m=k)by(unfold m,SourceCanonicalClasses.member,SourceTargetClasses.member;rewrite ownMajor;exact memberAt).
    rewrite datum,which;exists target,cv,caps.
    split;[exact reading|split;[exact major|split;[exact found|split;[exact name|split]]]].
    + rewrite levels,length_map,levelParameters;reflexivity.
    + split;[exact params|split;[exact indices|split]].
      * rewrite levels,<-levelParameters,BlockHoleFacts.instantiateLevels_identity;exact former.
      * intro n;unfold SourceCanonicalClasses.levels,SourceTargetClasses.levels;rewrite ownMajor,levels,<-levelParameters.
        unfold UniverseCompare.substFn;rewrite BlockHoleFacts.levelSubstGo_identity;reflexivity.
  - destruct(SourceConstructedOutsideSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb ownMajor fit)
      as[cv[caps[found[name[arity[params[indices levels]]]]]]].
    pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
      (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result))as classes.
    destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
      as[target[targetBound[reading[major[inClass memberTarget]]]]].
    destruct(proj2(AcceptedFormerDomains.map_runs _ _ _ _ _(SourceRecursorWitness.formers _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))
      target _(nth_error_nth'(genClasses g)defaultMajor targetBound))as[ty[typeAt run]].
    unfold classFormerTy in run;rewrite <-major,ownMajor,<-name,found in run;inversion run;subst ty.
    exists target,cv,caps;split;[exact reading|split;[exact major|split;[exact found|split;[exact name|split;[exact arity|split]]]]].
    + exact params.
    + split;[exact indices|split;[exact(nth_error_nth _ _ defaultExpr typeAt)|]].
      intro n;rewrite(levels phi);reflexivity.
Qed.
End Constructed.
End SourceConstructedGeneratedSelection.
Print Assumptions SourceConstructedGeneratedSelection.checked.
