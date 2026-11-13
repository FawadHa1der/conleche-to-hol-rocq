(** Prepare actual own-family recursor majors with the nested constructed
    model, preserving source normalization, K, eta, And and literal branches. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  NestedPassFacts NestedConstructorConstruction NestedFinalReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  NestedConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceEtaValues SourceEtaInvariant NullaryValueEta
  NestedBlockEtaTargets NestedStructurePayload NestedConstructorReading SourceEtaRows SourceTelescopeExtension
  SourceStructureReconstruction FittedParameterEquality CtorReturn SourceComparisonValues SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceKnot NestedSemanticData NestedStageReadings.
From ConLeche Require Import NestedEtaFabrication SourceEtaFabrication CoreReduction.
From ConLeche Require Import BlockRecursor SourceRecursorWitness SourceReturnedClassCoverage SourceTargetClasses
  ClassOwnMetadata RecursorBatchFacts StoredRuleOrigins StoredEtaSignature CheckedRuleK SourceMajorEtaPreparation NestedEtaPreparation IotaExecution AcceptedBlockMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module NestedOwnMajorPreparation.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Section Eta.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation dss:=(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result).
Local Abbreviation indexRows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result))out(em_cval final).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(NestedSemanticData.table dss).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition alignment:=NestedPassFacts.alignment _ _ _ _ _ _ _ facts.
Local Definition groups_run:=NestedPassFacts.groups _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Variable prior:SourceSignedFoundation.State C M H env old.
Local Definition old_installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Hypothesis verified:verifiedChecks mode=true.
Local Definition accepted:=NestedConstructorConstruction.accepted_run C M H env old mode fuel decl rawp q out result.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition current phi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl rawp q out result phi mode fuel verified.
Local Definition infer:=SourceServices.infer env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition sort:=SourceServices.sort env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition normal phi:=SourceKnot.whnf_sound env1 first phi(CoreKnot.pureKnot mode fuel)(current phi).
Local Definition equal:=SourceServices.defeq env1 first(CoreKnot.pureKnot mode fuel)current.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply NestedFinalReadings.names_unique with(decl:=decl);eassumption. Qed.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Import BlockRecursors.
Variables(nested:bool)(block:list ConstantInfo)(entries:list(ConstantVal*(TargetMajor*list Expr)))
  (g:BlockRecursors.ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis recfacts:SourceRecursorWitness.Facts ops env2 p nested(passParams q)(passTable q)
  (passReading q)(passClasses q)cvs block entries g pre gens.
Local Open Scope nat_scope.
Import BlockRecursors.
Lemma ctor_count:length ctors=k.
Proof.
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),length_map,length_combine.
  pose proof(f_equal (@length Name)(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run))as hn.
  rewrite length_map in hn.
  pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))as he.
  apply(f_equal (@length Name))in he;unfold InductiveBlocks.memberNames in he;rewrite length_map in he;lia.
Qed.
Lemma own:Forall(ClassOwnMetadata.Own p ctors(passParams q))(genClasses g).
Proof.
  eapply ClassOwnMetadata.classesNfs_own.
  - exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _
      (SourceReturnedClassCoverage.class_run _ _ _ _ _
        (NestedConstructorConstruction.pass C M H env old mode fuel decl rawp q out result))).
  - exact(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts).
Qed.
Lemma entry:forall i cv major rhss m,nth_error entries i=Some(cv,(major,rhss))->majorMember major=Some m->
  ClassOwnMetadata.Own p ctors(passParams q)major.
Proof.
  intros i cv major rhss m hi hm.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _
    (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts)i cv major rhss hi)
    as[c[hcv[hcl[hmajor hrun]]]].
  assert(hbound:c<length(genClasses g)).
  { destruct(Nat.lt_ge_cases c(length(genClasses g)));[assumption|rewrite hmajor,nth_overflow in hm by assumption;discriminate]. }
  rewrite hmajor;exact(proj1(Forall_forall _ _)own _ (nth_In _ _ hbound)).
Qed.
Theorem eta_builder:forall i cv major rhss m,
  nth_error entries i=Some(cv,(major,rhss))->majorMember major=Some m->m<k->
  forall next(model:EnvModel next),SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall rule ctor np nf T levels former caps,
  In rule(tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)->rr_eta rule=true->
  Env_find next(rr_ctor rule)=Some(CICtor ctor np nf)->
  getAppFn(IotaExecution.piResult(cv_type ctor))=EConst T levels->Env_find next T=Some(CIInd former caps)->
  cv_lparams ctor=cv_lparams former /\caps_etaCtor caps=rr_ctor rule /\
  forall phi us ps x,length us=length(cv_lparams ctor)->length ps=caps_etaParams caps->
  IsTy(SpineModel.apps(SourceProjectionTypes.head(em_cval model)next phi T us)ps)->
  x ∈ˢ SpineModel.apps(SourceProjectionTypes.head(em_cval model)next phi T us)ps->x<>pt->
  let xs:=map(fun j=>field(S j)x)(seq 0(caps_etaFields caps))in
  SpineModel.Slots(SourceProjectionTypes.head(em_cval model)next phi(caps_etaCtor caps)us)(ps++xs) /\
  SpineModel.apps(SourceProjectionTypes.head(em_cval model)next phi(caps_etaCtor caps)us)(ps++xs)=x.
Proof.
  intros i cv major rhss m hi hm hb next model extension rule ctor np nf T levels former caps hr heta hc hh hT.
  pose proof(entry i cv major rhss m hi hm)as hmetadata.
  destruct(hmetadata m hm)as[_[_[_[_[_[hctors _]]]]]].
  destruct(StoredRuleOrigins.member _ _ _ _ _ _ hr)as[j[c[n[rhs[hj[hca[hrhs[hname rest]]]]]]]].
  rewrite hctors in hca.
  assert(hcs:nth_error ctors m=Some(nth m ctors[]))by(apply nth_error_nth';rewrite ctor_count;exact hb).
  destruct(NestedConstructorConstruction.constructor_values C M H env old mode fuel decl rawp q out result m _ hcs j c n hca)as[hc2 hvalue].
  assert(ext2:SourceModelExtension.Holds env2(em_cval middle)next(em_cval model)).
  { exact(SourceModelExtension.trans _ _ _ _ _ _
      final_growth extension). }
  pose proof(SourceModelExtension.lookup _ _ _ _ ext2 _ _ hc2)as hcNext.
  rewrite <-hname,hc in hcNext;inversion hcNext;subst c np n.
  pose proof(NestedFinalReadings.ctor_runs C M H env old mode fuel decl rawp q out result m _ hcs)as hsum.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum)j ctor nf hca)
    as[sorts[hs hcheck]].
  pose proof(CheckedRuleK.constructor_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)as hhead.
  rewrite hh in hhead;inversion hhead;subst T levels.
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
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result))_ _ hfirst)as hformer2.
  pose proof(SourceModelExtension.lookup _ _ _ _ ext2 _ _ hformer2)as hformerNext.
  rewrite hT in hformerNext;inversion hformerNext;subst former caps.
  destruct(StoredEtaSignature.compatible _ _ _ _ _ _ hr heta ctor(ctxNumParams ctx)nf _ _ _ _
    ltac:(rewrite hname;exact hc2)hh hformer2)as[he[hn hl]].
  split;[exact hl|split;[exact hn|]].
  intros phi us ps x hu hp ht hx hne xs.
  rewrite hn.
  eapply NestedEtaPreparation.future with(sourceNp:=sourceNp)(decl:=decl)(rawp:=rawp)(q:=q)(result:=result)
    (T:=nth m(ctxNames ctx)NAnon)(former:=nth m cvs InductiveBlocks.defaultCV)
    (ctor:=ctor)(np:=ctxNumParams ctx)(nf:=nf).
  all:first[eassumption|exact hfirst|apply nth_In;exact hb|
    rewrite hname;exact(SourceModelExtension.lookup _ _ _ _
      final_growth _ _ hc2)].
Qed.
Theorem prepared:forall i cv major rhss m,
  nth_error entries i=Some(cv,(major,rhss))->majorMember major=Some m->m<k->
  forall next(model:EnvModel next),SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall phi runmode limit,
  (forall f d e ty,f<=limit->CoreReduction.inferIO(CoreKnot.pureKnot runmode f)next d e=ret ty->SourceClaims.IO next model phi d e ty)->
  (forall f d e nf,f<=limit->CoreReduction.whnf(CoreKnot.pureKnot runmode f)next d e=ret nf->SourceClaims.Red next model phi d e nf)->
  forall f mode' d recName a b,f<=limit->verifiedChecks mode'=true->
  MajorPreparation.prepareMajor mode'(CoreReduction.majorCalls(CoreKnot.pureKnot runmode f))next d recName
    (tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)a=ret b->
  SourceClaims.Red next model phi d a b.
Proof.
  intros i cv major rhss m hi hm hb next model extension phi runmode limit io norm f mode' d recName a b hf hv hr.
  eapply SourceMajorEtaPreparation.prepared;try eassumption.
  intros rule ctor np nf T levels former caps hmem heta hc hh hT.
  destruct(eta_builder i cv major rhss m hi hm hb next model extension rule ctor np nf T levels former caps hmem heta hc hh hT)
    as[hl[he builder]];split;[exact hl|split;[exact he|exact(builder phi)]].
Qed.
End Eta.
End NestedOwnMajorPreparation.
Print Assumptions NestedOwnMajorPreparation.prepared.
