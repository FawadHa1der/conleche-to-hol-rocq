(** An actual selected own-member stored rule has the retained constructor
    row, datum, checked declaration and source lookups used by its model.
    K flags recover the real singleton/nullary shape, including the selected
    constructor position. No equality of independent generator runs is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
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
  GeneralEtaFabrication GeneralEtaPreparation SourceEtaFabrication CoreReduction SourceProjectionInvariant
  GeneralBlockRecursorConstruction GeneralBlockRecursorRuns SourceRecursorWitness SourceMajorEtaPreparation
  IotaExecution StoredRuleOrigins StoredEtaSignature CheckedRuleK AcceptedBlockMetadata ClassOwnMetadata.
From ConLeche Require Import KFieldShape.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockRuleSelection.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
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
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation middle:=(GeneralBlockConstruction.middle C M H env old ops rawp q out result).
Variable witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl.
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Hypothesis pass:checkBlockPass ops env rawp isRec=ret q.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Local Definition ctor_count:=GeneralBlockRecursorRuns.ctor_count C M H env old ops rawp q out result.
Theorem source:forall i cv major rhss m,
  nth_error entries i=Some(cv,(major,rhss))->majorMember major=Some m->m<k->
  forall rule,In rule(tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)->
  exists j ctor nf rhs recorded datum sorts,
    nth_error(tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
    nth_error(majorCtors major)j=Some(ctor,nf) /\
    nth_error(nth m ctors[])j=Some(ctor,nf) /\
    nth_error(data m)j=Some datum /\
    ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded datum /\
    checkSumCtor ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
      (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor nf(nth m cvs InductiveBlocks.defaultCV)=ret(ctor,sorts) /\
    Env_find env2(cv_name ctor)=Some(CICtor ctor(ctxNumParams ctx)nf) /\
    Env_find env1(nth m(ctxNames ctx)NAnon)=Some(CIInd(nth m cvs InductiveBlocks.defaultCV)(InductiveBlocks.blockCapsAt p m isRec)) /\
    nth_error rhss j=Some rhs /\rr_ctor rule=cv_name ctor /\rr_nfields rule=nf /\
    rr_ctorParams rule=ctxNumParams ctx /\rr_rhs rule=rhs /\rr_fire rule=FirePlain /\
    (rr_k rule=true->nf=0 /\j=0 /\caps_ruleK(InductiveBlocks.blockCapsAt p m isRec)=true).
Proof.
  intros i cv major rhss m hi hm hb rule hr.
  pose proof(GeneralBlockRecursorRuns.entry C M H env old ops decl rawp q out result witness pass
    i cv major rhss m hi hm)as hmetadata.
  destruct(hmetadata m hm)as[_[_[_[_[_[hctors _]]]]]].
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ hr)as[j[ctor[nf[rhs[hj[hca[hrhs[hname[hnf[hnp[hv hfire]]]]]]]]]]].
  assert(hca':nth_error(nth m ctors[])j=Some(ctor,nf))by(now rewrite <-hctors).
  assert(hcs:nth_error ctors m=Some(nth m ctors[]))by(apply nth_error_nth';rewrite ctor_count;exact hb).
  destruct(GeneralBlockConstruction.constructor_values C M H env old ops rawp q out result m _ hcs j ctor nf hca')as[hc2 hvalue].
  pose proof(GeneralBlockReadings.ctor_runs C M H env old mode fuel rawp q out result m _ hcs)as hsum.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum)j ctor nf hca')as[sorts[hs hcheck]].
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ alignment m _ hcs)as[os[ds[hos[hds htriple]]]].
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ htriple j(ctor,nf)hca')as[recorded[datum[hrecorded[hd hdatum]]]].
  assert(hdatumpos:nth_error(data m)j=Some datum)by(rewrite(nth_error_nth _ _ []hds);exact hd).
  assert(hnames:map cv_name cvs=ctxNames ctx)by(exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)).
  assert(hml:m<length cvs)by(apply(f_equal (@length Name))in hnames;rewrite length_map in hnames;lia).
  assert(hcv:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV))by(apply nth_error_nth';exact hml).
  assert(hnameM:cv_name(nth m cvs InductiveBlocks.defaultCV)=nth m(ctxNames ctx)NAnon).
  { assert(hn:nth_error(ctxNames ctx)m=Some(cv_name(nth m cvs InductiveBlocks.defaultCV)))
      by(rewrite <-hnames,nth_error_map,hcv;reflexivity).
    symmetry;exact(nth_error_nth _ _ NAnon hn). }
  pose proof(AcceptedBlockMetadata.former_lookup ops env env1 rawp p isRec cvs ctx holes block_run context_run unique m _ hcv)as hfirst.
  rewrite hnameM in hfirst.
  pose proof(SourceModelExtension.lookup _ _ _ _
    (SourceModelExtension.grows _ _ _ _(GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result))_ _ hfirst)as hformer2.
  pose proof(proj1(proj2(proj2(GeneralBlockRecursorRuns.layout C M H env old ops decl rawp q out result witness pass
    i cv major rhss m hi hm hb))))as hparams.
  rewrite hparams in hnp;rewrite hm in hfire.
  exists j,ctor,nf,rhs,recorded,datum,sorts.
  do 14(split;[assumption|]).
  intro hk.
  destruct(CheckedRuleK.accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck hr hk
    ltac:(rewrite hname;exact hc2)hformer2)as[hz hcap].
  pose proof(KFieldShape.fields ops env env1 rawp p isRec cvs ctx holes ctors outs dss sortss
    block_run context_run groups_run alignment m hb hcap)as hfields.
  assert(hjBound:j<length(FlatBlockAccessibility.fields ctx data m)).
  { unfold FlatBlockAccessibility.fields;rewrite length_map;apply nth_error_Some;rewrite hdatumpos;discriminate. }
  rewrite hfields in hjBound;cbn[length]in hjBound;split;[exact hz|split;[lia|exact hcap]].
Qed.
End Eta.
End GeneralBlockRuleSelection.
Print Assumptions GeneralBlockRuleSelection.source.
