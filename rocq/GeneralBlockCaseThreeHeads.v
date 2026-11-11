(** The executed case-three level certificate identifies both actual
    constructor and former heads with their retained recursor valuation.
    Agreement is required only on declared universe names. *)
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
From ConLeche Require Import GeneralBlockCallFit GeneralBlockCarrierFacts GeneralBlockRuleSelection
  GeneralBlockGraphRule SourceRuntimeArguments SourcePreparedRuleContext SourceConstants SourceComparisonValues
  SourceSpines SourceFrame SourceContext StoredRhsScopeInstall CachedStoredFrames OpenSyntaxFacts.
From ConLeche Require Import SourceConstructorInjection GeneralBlockConstructorReading IotaExecution SourceIotaCertificates PlainFireUniverse SourceDeclaredValueAgreement SourceLevelSupport GeneralBlockRuntimeHead.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockCaseThreeHeads.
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
Theorem heads:forall next(model:EnvModel next),
  SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall i rcv major rhss m,nth_error entries i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  forall rule j ctor nf,nth_error ctors m=Some(nth m ctors[])->nth_error(nth m ctors[])j=Some(ctor,nf)->
  rr_fire rule=FirePlain->forall theta runmode runops dep us ctorUs args margs,
  verifiedChecks runmode=true->length us=length(cv_lparams rcv)->length ctorUs=length(ctxLps ctx)->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)args(InductiveBlocks.rulePrefixAt p i)))=true->
  IotaExecution.fireCheck runmode runops next dep rcv(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
    rule ctor us ctorUs args margs=ret true->
  let phi:=Level_substFn theta(cv_lparams rcv)us in
  SourceProjectionTypes.head(em_cval model)next theta(nth m(ctxNames ctx)NAnon)ctorUs=
    CurriedFormerInstallation.curried C M H cval env1 phi ctx(w phi)(u phi)ids data base(pds m)m /\
  SourceProjectionTypes.head(em_cval model)next theta(cv_name ctor)ctorUs=
    CurriedConstructorInstallation.curried C M H cval env1 phi ctx(w phi)(u phi)ids data base
      (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m j.
Proof.
  intros next model extension i rcv major rhss m he hm hb rule j ctor nf hcs hrow hplain
    theta runmode runops dep us ctorUs args margs hmode hu hcu hcase hrun phi.
  assert(hall:In(ctor,nf)(concat ctors))by(apply in_concat;exists(nth m ctors[]);split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hrow)]).
  assert(hls:cv_lparams ctor=ctxLps ctx).
  { eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  pose proof(GeneralBlockRuntimeHead.levels C M H env old ops rawp q out result decl witness i rcv major rhss he)as hrec.
  assert(hnames:forall n,In n(cv_lparams ctor)->In n(cv_lparams rcv)).
  { intros n hin;rewrite hls in hin;rewrite hrec.
    rewrite(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))in hin.
    unfold GeneratedRecursorLevels.params;destruct(InductiveBlocks.bs_large p);[right;exact hin|exact hin]. }
  assert(hagree:forall n,In n(ctxLps ctx)->UniverseCompare.substFn theta(ctxLps ctx)ctorUs n=phi n).
  { intros n hn;unfold phi.
    rewrite <-hls in hn|-*.
    rewrite(SourceLevelSupport.substitutions_agree (cv_lparams ctor)ctorUs theta ltac:(rewrite hls;symmetry;exact hcu)n hn).
    exact(PlainFireUniverse.plain runmode runops next dep rcv(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
      rule ctor us ctorUs args margs hmode hplain hcase hrun hu hnames theta n hn). }
  assert(hname:nth_error(ctxNames ctx)m=Some(nth m(ctxNames ctx)NAnon))by(apply nth_error_nth';exact hb).
  assert(hsd:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true).
  { eapply GeneralBlockReadings.sort_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  assert(hid:forall a,a<k->Level_allParamsDefined(ctxLps ctx)(isorts a)=true).
  { intros a ha;eapply GeneralBlockReadings.indices_declared;eassumption. }
  split.
  - destruct(GeneralBlockReadings.metadata C M H env old mode fuel sourceNp decl rawp q out result shape accepted m _ hname)
      as[ci[hc hl]].
    pose proof(SourceModelExtension.lookup _ _ _ _(GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result)_ _ hc)as hout.
    rewrite(SourceProjectionInvariant.head out(em_cval final)next(em_cval model)extension _ _ hout theta ctorUs).
    etransitivity;[exact(GeneralBlockReadings.final_former_read C M H env old mode fuel sourceNp decl rawp q out result
      shape old_installed resolution verified accepted theta ctorUs m _ hname hcu)|].
    eapply SourceDeclaredValueAgreement.former with(ks:=ctxLps ctx);try eassumption.
    eapply GeneralBlockReadings.declared with(sourceNp:=sourceNp)(decl:=decl);eassumption.
  - destruct(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result m _ hcs j ctor nf hrow)as[hc hv].
    pose proof(SourceModelExtension.lookup _ _ _ _(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)_ _ hc)as hout.
    rewrite(SourceProjectionInvariant.head out(em_cval final)next(em_cval model)extension _ _ hout theta ctorUs).
    etransitivity;[exact(GeneralBlockConstructorReading.head C M H env old mode fuel sourceNp decl rawp q out result
      shape old_installed verified accepted m _ hb hcs j ctor nf hrow theta ctorUs hcu)|].
    eapply SourceDeclaredValueAgreement.constructor with(ks:=ctxLps ctx);try eassumption.
    + eapply GeneralBlockConstructorReading.constructor_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    + pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m _ hcs)as hg.
      destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ hg j(ctor,nf)hrow)as[recorded[d[ho[hd hmatch]]]].
      change(nth_error(data m)j=Some d)in hd.
      unfold FlatBlockAccessibility.fields;rewrite length_map.
      apply nth_error_Some;rewrite hd;discriminate.
Qed.
End Eta.
End GeneralBlockCaseThreeHeads.
Print Assumptions GeneralBlockCaseThreeHeads.heads.
