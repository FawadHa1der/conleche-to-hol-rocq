(** Actual returned constructors supply all scopes and name-functional rows needed by generated minor selection. *)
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
From ConLeche Require Import SourceConstructedGeneratedReading GeneratedClassMinor GeneratedPrefixValues MotiveSlotFacts ClassFieldBounds
  FlatConstructorInstall NestedFrameCrest CachedStoredFrames CrestReading SpineModel GeneratedCallData.
From ConLeche Require Import SourceReturnedConstructorLookup SourceReturnedConstructorExecution GeneratedMinorNameSelection ClassMotiveOrder ClassCtorFacts ClassCanonicalEntry SourcePassTableScope InductiveStageScopes CachedBlockStatic SourceScopes SourceConstants AcceptedRecursorStages ContainerCtorLookup.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMinorInputs.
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
Variables(phi:Name->nat)(base:nat->V)(xs:list V).
Hypothesis fit:HoleMonotonicity.SpineFit(em_cval middle)envC phi base(FlatTelescopeAccessibility.readFields 0 pre)xs.
Theorem checked:forall c j cv nf,c<length recs->
  nth_error(majorCtors(SourceTargetClasses.major recs c))j=Some(cv,nf)->
  let target:=GeneratedCallData.classOf(passReading q)c in
  let x:=GeneratedCallData.constructor g(passReading q)c j in
  exists pos meta,
  classMinorSlot(passReading q)target(cv_name(ctorVal x))=ret(pos,meta) /\
  In x(nth target(genCtors g)[]) /\
  GeneratedMinorNameSelection.Functional(nth target(genCtors g)[]) /\
  Scoped(genNumParams g)(ctorDeclared x) /\Scoped(genNumParams g)(ctorWalked x) /\
  (forall a,In a(majorArgs(nth target(genClasses g)defaultMajor))->Scoped(genNumParams g)a) /\
  ClassMotiveOrder.Ordered 0(readSlots(passReading q)) /\
  classCtorOf(CoreKnot.opsAt mode fuel)envC(passShape q)(map cv_type(passFormers q))(passReading q)(genClasses g)target(cv,nf)=ret x.
Proof.
  intros c j cv nf cb selected target x.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c j cv nf cb selected)
    as[targetBound[majorAt[ctorAt[ctorRun[ctorValue[ctorCount rhs]]]]]].
  fold target in targetBound,majorAt,ctorAt,ctorRun;fold x in ctorAt,ctorRun,ctorValue,ctorCount.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c cb)
    as[other[otherBound[otherAt[majorAt'[inClasses memberTarget]]]]].
  assert(other=target)by(unfold target,GeneratedCallData.classOf;exact(eq_sym(nth_error_nth _ _ 0 otherAt))).
  subst other.
  assert(enough:InductiveBlocks.bs_nP(passShape q)<=length xs).
  { pose proof(SourceConstructedClassContext.checked C M H env old prior mode fuel sourceNp decl raw q out result
      shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c cb fit)as[h rest].
    rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context))))in h;exact h. }
  pose proof(proj1(SourceConstructedGeneratedFrame.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs c target(genNumParams g)
    cb fit otherAt ltac:(rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);reflexivity)
    ltac:(rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts);exact enough)))as argsScope.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ ctorRun)
    as[entry[pos[meta[fvs[tail[kinds[declared[inside[name[slot[opened[kindsRun[agree[specialized shapeX]]]]]]]]]]]]]].
  assert(slotX:classMinorSlot(passReading q)target(cv_name(ctorVal x))=ret(pos,meta)).
  { rewrite ctorValue;exact slot. }
  assert(functional:GeneratedMinorNameSelection.Functional(nth target(genCtors g)[])).
  { destruct(proj2(AcceptedRecursorStages.classes_ctor_runs _ _ _ _ _ _ _ _ _
      (SourceRecursorWitness.constructors _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts))target _
      (nth_error_nth'(genClasses g)defaultMajor targetBound))as[row[rowAt run]].
    cbn[Nat.add]in run;rewrite <-majorAt in run.
    rewrite(nth_error_nth _ _ [] rowAt);apply(GeneratedMinorNameSelection.checked_functional _ _ _ _ _ _ _ _ _ run).
    apply(ContainerCtorLookup.functional envC).
    exact(SourceReturnedConstructorLookup.checked C M H env old mode fuel decl raw q out result
      nested block recs g pre gens facts c cb). }
  assert(storedScope:SourceScopes.Scoped envC).
  { pose proof(SourceConstructedGenerator.static C M H env old prior)as static.
    pose proof(CachedBlockStatic.scopes _ (SourcePassTableScope.first _ _ _ _ _ passed static))as firstScope.
    pose proof(InductiveStageScopes.constructors _ _ _ _ _ _ _ firstScope(NestedPassFacts.groups _ _ _ _ _ _ _ source))as nextScope.
    rewrite <-(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context))))in nextScope;exact nextScope. }
  destruct(SourceReturnedConstructorLookup.checked C M H env old mode fuel decl raw q out result
    nested block recs g pre gens facts c cb cv nf(nth_error_In _ _ selected))as[cp found].
  pose proof(proj1(storedScope _ _ found))as cvScope.
  change(SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv))in cvScope.
  assert(rawScope:Scoped 0(targetCtorAt(nth target(genClasses g)defaultMajor)cv)).
  { destruct cvScope as[levels[nofree closed]];unfold targetCtorAt.
    destruct(majorMember(nth target(genClasses g)defaultMajor));split;
      try rewrite NestedFrameCrest.levels_range;try rewrite CachedStoredFrames.levels_bound;
      try exact closed;pose proof(FlatConstructorInstallation.hasFvar_range _ nofree);lia. }
  assert(declaredScope:Scoped(genNumParams g)(ctorDeclared x)).
  { rewrite shapeX;cbn[ctorDeclared].
    apply(ConstructorCrestReading.instPisWith_scoped _ (targetCtorAt(nth target(genClasses g)defaultMajor)cv)declared _ argsScope);[destruct rawScope;lia|exact(proj2 rawScope)|exact specialized]. }
  assert(walkedScope:Scoped(genNumParams g)(ctorWalked x)).
  { rewrite shapeX;cbn[ctorWalked];rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts).
    exact(SourcePassTableScope.class_entry_at mode fuel env raw(InductiveBlocks.blockRawRec raw)q
      (SourceConstructedGenerator.static C M H env old prior)passed envC _ _
      (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)target entry inside). }
  exists pos,meta;split;[exact slotX|split;[exact(nth_error_In _ _ ctorAt)|split;[exact functional|]]].
  split;[exact declaredScope|split;[exact walkedScope|split;[exact argsScope|split]]].
  - exact(ClassMotiveOrder.checked_ordered _ _ _ _ _ _ _ classes).
  - exact ctorRun.
Qed.
End Constructed.
End SourceConstructedMinorInputs.
Print Assumptions SourceConstructedMinorInputs.checked.
