(** Every generated own-member entry carries the actual persistent runtime
    contract. Successful source runs dispatch to K, full-certificate or
    positive-carrier graph reductions. No global nonpoint-major or
    elimination-regime hypothesis is used. *)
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
From ConLeche Require Import SourceConstructorInjection GeneralBlockConstructorReading SourceIotaCertificates NonpointRuleSource GeneralBlockCaseThreeStep GeneralBlockPositiveStep GeneralBlockKStep GeneralBlockRuleUniverse
  GeneralOwnMajorPreparation SourceRecursorEvidence IotaExecution IotaRunFacts SourceKnot CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralOwnRecursorEvidence.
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
Theorem entry:forall i rcv major rhss m,
  nth_error entries i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  SourceRecursorEvidence.At out(em_cval final)(cv_name rcv)rcv
    (InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
    (tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss).
Proof.
  intros i rcv major rhss m he hm hb next model extension hlookup theta limit runmode hmode lower dep e us reduct hh hrun.
  destruct(IotaRunFacts.iota_success runmode(MajorPreparation.fullOps(CoreReduction.majorCalls(CoreKnot.pureKnot runmode limit)))
    (MajorPreparation.prepareMajor runmode(CoreReduction.majorCalls(CoreKnot.pureKnot runmode limit)))next dep e reduct hrun)
    as(name&us'&cv&mi&rp&rules&prepared&hhead&hc&hlen&hus&htype&hprepare&hpreparedRun).
  rewrite hh in hhead;inversion hhead;subst name us'.
  rewrite hlookup in hc;inversion hc;subst cv mi rp rules.
  assert(hred:SourceClaims.Red next model theta dep
    (nth(InductiveBlocks.majorIdxAt p i)(getAppArgs e)(EBVar 0))prepared).
  { eapply GeneralOwnMajorPreparation.prepared with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
      (i:=i)(cv:=rcv)(major:=major)(rhss:=rhss)(m:=m)(runmode:=runmode)(limit:=limit).
    all:try eassumption.
    - intros f d a T hf hr;exact(SourceKnot.io_sound next model theta _(lower f runmode hf hmode)d a T hr).
    - intros f d a b hf hr;exact(SourceKnot.whnf_sound next model theta _(lower f runmode hf hmode)d a b hr).
    - reflexivity. }
  destruct(IotaRunFacts.prepared_success _ _ _ _ _ _ _ _ _ _ _ _ hpreparedRun)
    as(ctorName&ctorUs&ctor&np&nf&rule&hctorHead&hctor&hselected&hargs&hfire&hreduct).
  destruct(IotaRunFacts.selected_rule_stored _ _ _ hselected)as[hr hname].
  subst reduct;rewrite <-hname in hctorHead,hctor.
  destruct(rr_k rule)eqn:hk.
  - eapply GeneralBlockKStep.reduction with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
      (i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)(m:=m);eassumption.
  - destruct(IotaExecution.iotaCase3 next rule ctor
      (fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)(getAppArgs e)(InductiveBlocks.rulePrefixAt p i))))eqn:hcase.
    + destruct(GeneralBlockRuleSelection.source C M H env old mode fuel decl rawp q out result accepted witness pass
        i rcv major rhss m he hm hb rule hr)as(j&cv'&nf'&rhs&recorded&datum&sorts&hselectedRule).
      destruct hselectedRule as(_&_&_&_&_&_&_&_&_&_&_&_&_&hplain&_).
      assert(hcu:length ctorUs=length(cv_lparams ctor)).
      { pose proof(proj1(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ hfire hmode hcase))as hl.
        unfold IotaExecution.recFireComparands in hl;rewrite hplain in hl;cbn[fst]in hl.
        pose proof(f_equal (@length nat)(UniverseCompare.isEquivList_sound _ _ hl(fun _=>0)))as hn.
        rewrite !length_map in hn;exact hn. }
      eapply GeneralBlockCaseThreeStep.reduction with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
        (i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)(m:=m)(actor:=ctor)(anp:=np)(anf:=nf)
        (runmode:=runmode)(runops:=MajorPreparation.fullOps(CoreReduction.majorCalls(CoreKnot.pureKnot runmode limit))).
      all:try eassumption.
      * intros a T ht;exact(SourceKnot.infer_sound next model theta _(lower limit runmode ltac:(lia)hmode)dep a T ht).
      * intros a b ht;exact(SourceKnot.defeq_sound next model theta _(lower limit runmode ltac:(lia)hmode)dep a b ht).
    + assert(hpositive:Level_eval(Level_substFn theta(GeneratedRecursorLevels.params p)us)(ctxSort ctx)<>0).
      { eapply GeneralBlockRuleUniverse.positive with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
          (i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)(m:=m)(next:=next)(model:=model)(rule:=rule)(ctor:=ctor)
          (np:=np)(nf:=nf)(args:=getAppArgs e)(rp:=InductiveBlocks.rulePrefixAt p i);eassumption. }
      eapply GeneralBlockPositiveStep.reduction with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(witness:=witness)
        (i:=i)(rcv:=rcv)(major:=major)(rhss:=rhss)(m:=m);eassumption.
Qed.
End Eta.
End GeneralOwnRecursorEvidence.
Print Assumptions GeneralOwnRecursorEvidence.entry.
