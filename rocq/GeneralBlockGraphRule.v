(** Graph computation for an actual stored rule, specialized to the same
    constructed final model and its retained finite slot/assignment witness.
    All uniform reading, scoping and checker-service premises are derived
    from the accepted pass and the checked bare-RHS construction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecCheck BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  SourceFlatPassWitness GeneralBlockConstruction GeneralBlockReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  GeneralConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceEtaValues SourceEtaInvariant NullaryValueEta
  GeneralBlockEtaTargets GeneralStructurePayload GeneralBlockConstructorReading SourceEtaRows SourceTelescopeExtension
  SourceStructureReconstruction FittedParameterEquality CtorReturn SourceComparisonValues
  GeneralBlockRecursorConstruction SourceRecursorWitness SourcePrefixConditions BlockRecursor FlatTeleAcc TupleTower
  GeneralBlockPrefixReading GeneralBlockRecursorRuns GeneralBlockRuleSupport GeneralBlockCheckedRecursors
  SourceInstantiatedRuleContract SourceCertifiedInstalledRule ResolvedBlockValues GeneratedRecursorLevels FrozenBlockRecursor
  RecursiveMinor BlockPrefixPositions GeneratedSlotModel GeneratedSlotList SignatureReading BareRecursorModel SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockGraphRule.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Lemma combine_left:forall A B(xs:list A)(ys:list B),length xs=length ys->map fst(combine xs ys)=xs.
Proof.
  intros A B xs;induction xs;intros[|y ys]h;cbn[length]in h;try discriminate;[reflexivity|].
  cbn[combine map fst];f_equal;apply IHxs;lia.
Qed.
Section Eta.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition equal:=GeneralBlockConstruction.equal_first C M H env old ops rawp q out result.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Variable witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation middle:=(GeneralBlockConstruction.middle C M H env old ops rawp q out result).
Local Abbreviation g:=(GeneralBlockRecursorConstruction.generator C M H env old ops rawp q out result decl witness).
Local Abbreviation pre:=(GeneralBlockRecursorConstruction.prefix C M H env old ops rawp q out result decl witness).
Local Definition recfacts:=GeneralBlockRecursorConstruction.facts C M H env old ops rawp q out result decl witness.
Local Definition growth12:=GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Lemma gen_params:genParams g=ctxParams ctx.
Proof. exact(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma gen_np:genNumParams g=ctxNumParams ctx.
Proof.
  rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts).
  exact(eq_sym(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts)).
Qed.
Lemma prefix_run:prefixBinders g=Some pre.
Proof. exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Local Definition defeq0 phi:=SourceServices.defeq env old(CoreKnot.pureKnot mode fuel)calls0 phi.
Local Definition ctor_runs:=GeneralBlockReadings.ctor_runs C M H env old mode fuel rawp q out result.
Local Definition levels:=GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape.
Hypothesis pass:checkBlockPass ops env rawp isRec=ret q.
Hypothesis rhs_checked:GeneralBlockCheckedRecursors.Holds C M H env old ops rawp q out result decl witness.
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Local Abbreviation gens:=(GeneralBlockRecursorConstruction.signatures C M H env old ops rawp q out result decl witness).
Local Abbreviation sss:=(GeneralBlockRecursorConstruction.slot_rows C M H env old ops rawp q out result decl witness).
Local Abbreviation slots:=(fun m j=>nth j(nth m sss[])[]).
Local Abbreviation env3:=(BlockRecursors.consBlockRecsT(Env_find env2)p 0 entries env2).
Local Abbreviation model3:=(GeneralBlockRecursorConstruction.recursor_model C M H env old ops rawp q out result decl witness).
Local Abbreviation envR:=(GeneratedRecursorCheck.classFeR p(genClasses g)gens(readClasses(passReading q))env2).
Local Definition recgrow:=GeneralBlockRecursorConstruction.recursor_growth C M H env old ops rawp q out result decl witness.
Local Definition assigned:=GeneralBlockRecursorConstruction.assigned C M H env old ops rawp q out result decl witness.
Local Definition check_members:=(combine(InductiveBlocks.bs_members p)cvs).
Lemma members_shape:map fst check_members=InductiveBlocks.bs_members p.
Proof.
  unfold check_members;apply combine_left.
  pose proof(f_equal (@length Name)(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run))as hn.
  rewrite length_map in hn.
  pose proof(f_equal (@length Name)(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))as he.
  unfold InductiveBlocks.memberNames in he;rewrite length_map in he;lia.
Qed.
Theorem future:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall theta recUs i rcv major rhss m j cv nf xs values is,
  let phi:=Level_substFn theta(GeneratedRecursorLevels.params p)recUs in
  length recUs=length(cv_lparams rcv)->nth_error entries i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  nth_error(majorCtors major)j=Some(cv,nf)->
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is->
  ConstructorDecoding.Fit C M H cval env1 phi(u phi)
    (MemberHoleFrames.frame C M H cval env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values)
    m(TupleTowers.tupW C M(u phi m)is)j xs->
  IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M
    (FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is)->
  exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
    rr_ctor rule=cv_name cv /\rr_nfields rule=nf /\rr_fire rule=FirePlain /\
    (forall rho,WellDenoted(em_cval model)next theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)) /\
      interp(em_cval model)next theta rho(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))=
      interp(em_cval model)next theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule))) /\
    SpineModel.Slots(interp(em_cval model)next theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)))(values++xs) /\
    SpineModel.apps(interp(em_cval model)next theta base(EConst(cv_name rcv)recUs))
      (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
    SpineModel.apps(interp(em_cval model)next theta base(instantiateLevels(cv_lparams rcv)recUs(rr_rhs rule)))(values++xs).
Proof.
  intros next model extension theta recUs i rcv major rhss m j cv nf xs values is phi hu he hm hb hj hv his hfit hmem.
  eapply SourceInstantiatedRuleContract.future with(env0:=env)(model0:=old)(model1:=first)(model2:=middle)
    (model3:=model3)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g)(pre:=pre)
    (isorts:=isorts)(dss:=dss)(ctors:=ctors)(outs:=outs)(sortss:=fun r=>nth r sortss[])
    (rd:=passReading q)(initial:=passClasses q)(ms:=genClasses g)(prop:=InductiveBlocks.bs_isProp p)(large:=InductiveBlocks.bs_large p)
    (slots:=slots)(formerTys:=genFormerTys g)(block:=decl)(gens:=gens)(envR:=envR)(out:=entries)
    (checkedMembers:=check_members)(checkedSorts:=sortss)(nested:=blockNestedBit p(passKinds q))(generated:=entries).
  all:try first[eassumption|reflexivity|exact block_run|exact context_run|exact growth|exact growth12|exact alignment|
    exact ctor_runs|exact levels|exact gen_params|exact gen_np|exact prefix_run|exact index_fields|exact normal|
    exact infer|exact sort|exact(equal phi)|exact(types1 phi)|exact(defeq0 phi)|exact(types0 phi)|exact groups_run|
    exact recgrow|exact assigned|exact members_shape|
    exact(GeneralBlockConstruction.former_values C M H env old ops rawp q out result)|
    exact(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result)|
    exact(GeneralBlockRecursorConstruction.slot_matches C M H env old ops rawp q out result decl witness)|
    exact(GeneralBlockRecursorConstruction.generated C M H env old ops rawp q out result decl witness)|
    exact(SourceInstalledInvariant.scoped C M H env old old_installed)|
    exact(SourceRecursorWitness.slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.constructors _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.formers _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.prefix_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(SourceRecursorWitness.level _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)|
    exact(GeneralBlockRecursorRuns.ctor_count C M H env old ops rawp q out result)].
  all:try solve[eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockReadings.declared with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockReadings.sort_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockReadings.indices_declared;eassumption].
  all:try solve[eapply GeneralBlockReadings.metadata with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockReadings.arity with(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockRuleSupport.resolved with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockRuleSupport.ctor_support with(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockRuleSupport.ctor_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockRecursorRuns.classes;exact pass].
  all:try solve[eapply GeneralBlockRecursorRuns.ctor_unique with(decl:=decl);eassumption].
  all:try solve[intros;eapply GeneralBlockReadings.raw_framed with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockPrefixReading.annotated with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockPrefixReading.sized with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[eapply GeneralBlockPrefixReading.index_props with(sourceNp:=sourceNp)(decl:=decl);eassumption].
  all:try solve[rewrite(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts);reflexivity].
  all:try solve[exact(rhs_checked phi)].
  all:try solve[exact(SourceModelExtension.trans _ _ _ _ _ _
    (GeneralBlockRecursorConstruction.final_extension C M H env old ops rawp q out result decl witness)extension)].
  Unshelve. all:first[assumption|reflexivity|exact(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)].
  all:match goal with|- ?goal=>idtac "REMAINING_GRAPH_GOAL" goal end.
Qed.
End Eta.
End GeneralBlockGraphRule.
Print Assumptions GeneralBlockGraphRule.future.
