(** Accepted generated minors supply all actual field and recursive-IH scopes at the full prefix depth. *)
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
From ConLeche Require Import SourceConstructedMinorInputs GeneratedMinorPrefix GeneratedMinorInputScopes GeneratedMinorReading GeneratedMinorConclusion RecursorBatchFacts U4Slots GeneratedPrefixClosed GeneratedSlotList.
From ConLeche Require Import SourceConstructedMinorSelection GeneratedCallRun GeneratedRecursorTypeReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedMinorScopes.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck OpenTyping OpenSyntaxFacts FlatPositivityMono.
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
  exists ty fvs res ws ihs,
  minorTy g target x(length(genPrefix g))=Some ty /\
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(length(genPrefix g))=Some(fvs,res) /\
  targetPiDomsWith fvs(ctorWalked x)=Some ws /\
  optionMapM(GeneratedMinorReading.ihType g x(length(genPrefix g))fvs ws)
    (seq 0(length(GeneratedSlotList.rows x)))=Some ihs /\
  ConstructorU4Slots.FieldsScoped(length(genPrefix g))(map fvarTypeD fvs++ihs) /\
  Scoped(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g target x fvs res) /\
  P.mem C(GeneratedClassMinor.minorValue C M g(passReading q)xs c j)
    (interp(em_cval middle)envC phi(HoleMonotonicity.consList xs base)(readAt(length(genPrefix g))ty)) /\
  Scoped(length(genPrefix g))(ctorDeclared x) /\
  Forall(Scoped(length(genPrefix g)+ctorNumFields x))ws /\
  (forall l i t tele,nth_error(GeneratedSlotList.rows x)l=Some(i,(t,tele))->
    exists vs indices,ihParts g t tele(nth i ws defaultExpr)(length(genPrefix g)+ctorNumFields x)=Some(vs,indices) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(nth i ws defaultExpr) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(nth i fvs defaultExpr) /\
      Scoped(length(genPrefix g)+ctorNumFields x)(motVar g t)).
Proof.
  intros c j cv nf cb selected target x.
  destruct(SourceConstructedMinorSelection.checked C M H env old prior mode fuel sourceNp decl raw q out result
    shape verified TupleExt OccChoice TreeMeta nested block recs g pre gens facts phi base xs fit c j cv nf cb selected)
    as[pos[meta[ty[slot[generated[tyScope[member[declared[walked[args[ownMotive[rowMotives[tyAt tySupport]]]]]]]]]]]]].
  fold target x in slot,generated,tyScope,member,declared,walked,args,ownMotive,rowMotives.
  destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ generated)as[fvs[res[ws[ihs[opened[restored[ihRun exactTy]]]]]]].
  assert(binders:ConstructorU4Slots.FieldsScoped(length(genPrefix g))(map fvarTypeD fvs++ihs)).
  { exact(GeneratedMinorInputScopes.binders _ _ _ _ _ _ _ _ _ generated tyScope opened restored ihRun
      (proj2 declared)(proj2 walked)). }
  destruct ownMotive as[position[motive motiveBound]].
  assert(conclusion:Scoped(length(genPrefix g)+ctorNumFields x)(GeneratedMinorReading.conclusion g target x fvs res)).
  { exact(GeneratedMinorConclusion.scoped _ _ _ _ _ _ _ opened declared motive motiveBound args). }
  pose proof(GeneratedMinorInputScopes.restored_scopes g x fvs res ws opened restored walked)as wsScope.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q out result)as passed.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedConstructorExecution.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c j cv nf cb selected)
    as[targetBound[majorAt[ctorAt[ctorRun[ctorValue[ctorCount[rhs[rhsAt ruleRun]]]]]]]].
  fold target x in ruleRun.
  destruct(GeneratedCallRun.rows _ _ _ _ _ _ ruleRun)as[vs[tail[walks[opened'[restored' rows]]]]].
  rewrite opened in opened';inversion opened';subst vs tail.
  rewrite restored in restored';inversion restored';subst walks.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ opened))as fvsCount.
  destruct(GeneratedPrefixClosed.target_closed _ _ _ restored
    (proj1(proj2(GeneratedPrefixClosed.open_closed _ _ _ _ _ opened(proj2 declared))))(proj2 walked))as[wsCount wsClosed].
  exists ty,fvs,res,ws,ihs;split;[exact generated|split;[exact opened|split;[exact restored|split;[exact ihRun|]]]].
  split;[exact binders|split;[exact conclusion|split;[exact member|split;[exact declared|split;[exact wsScope|]]]]].
  intros l i t tele selectedRow.
  pose proof(nth_error_In _ _ selectedRow)as inRows.
  destruct(GeneratedSlotList.rows_member _ _ _ _ inRows)as[ib kind].
  destruct(rows i t tele inRows)as[vs[indices[name[parts named]]]].
  exists vs,indices;split;[exact parts|split].
  - apply(proj1(Forall_nth _ _)wsScope);lia.
  - split.
    + apply(proj1(Forall_nth _ _)(GeneratedRecursorTypeReading.openers_scope _ _ _ _ _ opened));lia.
    + destruct(rowMotives i t tele kind)as[mpos[mfound mbound]].
      unfold motVar,slotVar;rewrite mfound;split;cbn[fvarRange bvarBound];lia.
Qed.
End Constructed.
End SourceConstructedMinorScopes.
Print Assumptions SourceConstructedMinorScopes.checked.
