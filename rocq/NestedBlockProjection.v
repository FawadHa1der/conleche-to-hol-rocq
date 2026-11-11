(** The actual final block model satisfies the new projection typing
    invariant. Every premise about a table, former, constructor and field
    is recovered from accepted source runs and the constructed carrier. *)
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
  MajorPreparation SpineModel FormerReplacementReading NestedStructurePayload SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceKnot NestedSemanticData NestedStageReadings.
Import ListNotations.
Unset Implicit Arguments.
Module NestedBlockProjection.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Section Projection.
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
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Proof.
  pose proof context_run as hc;unfold blockNestCtx in hc;apply bind_ok in hc as[cv[hcv hc]];
    apply bind_ok in hc as[[ps tail][hp hc]];apply bind_ok in hc as[hs[hh hc]];inversion hc;reflexivity.
Qed.
Lemma prop_flag:InductiveBlocks.bs_isProp p=InductiveBlocks.levelIsProp(InductiveBlocks.bs_resSort p).
Proof.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ block_run)as[a[b[c[d[e[h1[h2[h3[h4[h5[hp rest]]]]]]]]]]];
    rewrite hp;reflexivity.
Qed.
Theorem new_entry:forall name i entry,
  SourceTableEntries.EntryOf p(combine(InductiveBlocks.bs_members p)(combine ctors sortss))name i entry->
  Env_findProj out name i=Some entry->forall phi us ps major rho,
  length us=length(pe_levelParams entry)->length ps=pe_numParams entry->
  MajorPreparation.entryFireOk entry us=true->
  IsTy(SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi name us)ps)->
  major ∈ˢ SpineModel.apps(SourceProjectionTypes.head(em_cval final)out phi name us)ps->
  WellDenoted(em_cval final)out phi(SourceProjectionReading.bodyFrame ps major rho)(SourceProjectionReading.body entry us) /\
  IsTy(interp(em_cval final)out phi(SourceProjectionReading.bodyFrame ps major rho)(SourceProjectionReading.body entry us)) /\
  field(S i)major ∈ˢ interp(em_cval final)out phi(SourceProjectionReading.bodyFrame ps major rho)(SourceProjectionReading.body entry us).
Proof.
  intros name i entry hnew visible phi us ps major rho hu hp fire hty hmem.
  destruct(SourceStructureRows.entry ops env1 p cvs ctors sortss groups_run name i entry hnew)
    as[m[ms[cv[nf[sorts[former[hms[hcv[hcs[hss[hzero[hctor generated]]]]]]]]]]]].
  destruct generated as[hname[hi[bodies[hbodies[hlen hentry]]]]];subst name entry.
  cbn[ProjTable_entry pe_levelParams pe_numParams]in hu,hp.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp[hparams hholes]]]].
  assert(hname:nth_error(ctxNames ctx)m=Some(cv_name(InductiveBlocks.ms_cvT ms))).
  { rewrite hnames;unfold InductiveBlocks.memberNames;rewrite nth_error_map,hms;reflexivity. }
  assert(hm:m<k)by(apply nth_error_Some;rewrite hname;discriminate).
  assert(hus:length us=length(ctxLps ctx))by(rewrite hlps;exact hu).
  assert(hps:length ps=ctxNumParams ctx)by(rewrite hnp;exact hp).
  set(psi:=UniverseCompare.substFn phi(ctxLps ctx)us).
  assert(hidx:ids m=[]).
  { cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv).
    exact(SourceStructureRows.indices_empty ops env env1 rawp p isRec cvs ctx holes block_run context_run m ms former hms hcv hzero). }
  assert(hcheck:checkSumCtor ops env1 env1(cv_name(InductiveBlocks.ms_cvT ms))(ctxLps ctx)(ctxNumParams ctx)0(ctxSort ctx)
    (InductiveBlocks.levelIsProp(ctxSort ctx))(InductiveBlocks.bs_large p)cv nf former=ret(cv,sorts)).
  { rewrite hlps,hnp,context_sort,<-prop_flag;exact hctor. }
  assert(hcheckFlag:checkSumCtor ops env1 env1(cv_name(InductiveBlocks.ms_cvT ms))(ctxLps ctx)(ctxNumParams ctx)0(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)cv nf former=ret(cv,sorts)).
  { rewrite prop_flag,<-context_sort;exact hcheck. }
  destruct(NestedStructurePayload.presentation C M H env old mode fuel sourceNp decl rawp q out result final final_growth
    shape prior verified OccChoice TupleExt TreeMeta m(cv_name(InductiveBlocks.ms_cvT ms))former cv nf sorts hname hcv hcs hidx hcheckFlag
    phi us ps major hus hps hty hmem)
    as[xs[rawbody[rawfields[leaf[hfit[retained[hrawps[hrawfields[hrawfit hinject]]]]]]]]].
  assert(extension:SourceModelExtension.Holds env1 cval out(em_cval final)).
  { exact(NestedFinalReadings.first_extension C M H env old mode fuel decl rawp q out result final final_growth). }
  unfold SourceProjectionReading.body;cbn[ProjTable_entry pe_levelParams pe_body].
  rewrite <-hlps;rewrite <-hnp in hbodies,fire;rewrite <-hlps,<-context_sort in fire.
  refine(SourceProjectionConstructor.typed C M H env1 first ops out(em_cval final)extension(em_cval_congr final)infer sort
    env1(cv_name(InductiveBlocks.ms_cvT ms))(ctxLps ctx)(ctxNumParams ctx)0(ctxSort ctx)(InductiveBlocks.bs_large p)
    cv nf former cv sorts hcheck _ rawbody rawfields leaf hrawps hrawfields bodies hbodies _ i(nth i bodies(ESort LZero))us
    hi ltac:(apply nth_error_nth';rewrite hlen;exact hi)fire phi base ps xs 0 major rho hfit hrawfit hinject).
  intros fieldIndex hfieldIndex;eapply SourceTableVisible.fields;[exact visible|exact hfieldIndex].
Qed.
Theorem installed:forall block,checkBlockTail ops block q=ret out->
  SourceProjectionTypes.Holds out(em_cval final).
Proof.
  intros block ht name i entry visible phi us ps major rho hu hp fire slots hty hmem.
  cbn zeta.
  destruct(checkBlockTail_run _ _ _ _ ht)as[rows[recs[hir[hrec htable]]]].
  destruct(SourceTableEntries.batch _ _ _ _ htable name i entry visible)as[hold|hnew].
  - pose proof(NestedConstructedFields.old_extension C M H env old mode fuel decl rawp q out result final final_growth)as ext.
    assert(hback:Env_findProj env name i=Some entry).
    { eapply SourceResolutionExtension.projection_back;[| | |exact hold].
      - intros n ci hf.
        pose proof(SourceModelExtension.lookup _ _ _ _ ext n ci hf)as hfinal.
        rewrite <-(SourceTableModel.lookup _ _ (checkBlockTables_constants _ _ _ _ htable)n);exact hfinal.
      - rewrite BlockProjectionScopes.recursor_tables,InductiveBlocks.consBlockCtors_tables.
        rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ block_run);apply InductiveBlocks.consBlockInds_tables.
      - exact(SourceDataInvariant.table_presence _ _ (SourceInstalledInvariant.data C M H env old old_installed)). }
    destruct(SourceProjectionInvariant.former env name i entry hback)as[ci hc].
    rewrite(SourceProjectionInvariant.head _ _ _ _ ext name ci hc)in slots,hty,hmem.
    destruct(SourceDataInvariant.projection_types _ _ (SourceInstalledInvariant.data C M H env old old_installed)
      name i entry hback phi us ps major rho hu hp fire slots hty hmem)as[hw[htb hfield]].
    destruct(SourceModelExtension.denotation _ _ _ _ ext _ phi _ hw)as[he hnew].
    split;[exact hnew|].
    exact(eq_ind _ (fun value=>IsTy value /\ field(S i)major ∈ˢ value)(conj htb hfield)_ (eq_sym he)).
  - exact(new_entry name i entry hnew visible phi us ps major rho hu hp fire hty hmem).
Qed.
End Projection.
End NestedBlockProjection.
Print Assumptions NestedBlockProjection.new_entry.
Print Assumptions NestedBlockProjection.installed.
