(** The actual final block model satisfies the new projection typing
    invariant. Every premise about a table, former, constructor and field
    is recovered from accepted source runs and the constructed carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  SourceFlatPassWitness GeneralBlockConstruction GeneralBlockReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  GeneralConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockProjection.
Import BlockInstallation BlockPositivity UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Lemma singleton:forall X Y Z(R:X->Y->Z->Prop)x ys zs,
  ConstructorDataExtraction.ListTriple R[x]ys zs->exists y z,zs=[z] /\R x y z.
Proof.
  intros X Y Z R x ys zs hr;inversion hr as[|a y z xs ys' zs' hxy ht];subst.
  inversion ht;subst;exists y,z;split;[reflexivity|exact hxy].
Qed.
Section Projection.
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
  assert(hread:SourceProjectionTypes.head(em_cval final)out phi(cv_name(InductiveBlocks.ms_cvT ms))us=
    CurriedFormerInstallation.curried C M H cval env1 psi ctx(w psi)(u psi)ids data base(pds m)m).
  { eapply GeneralBlockReadings.final_former_read with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  rewrite hread in hty,hmem.
  assert(hidx:ids m=[]).
  { cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv).
    exact(SourceStructureRows.indices_empty ops env env1 rawp p isRec cvs ctx holes block_run context_run m ms former hms hcv hzero). }
  assert(hplen:length ps=length(pds m)).
  { unfold AcceptedMotiveRange.parameters;rewrite(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run m hm);exact hps. }
  destruct(SourceStructureFormer.saturated C M H cval env1 psi ctx(w psi)(u psi)ids data base(pds m)m ps hidx hplen hty major hmem)
    as[hpf hcarrier].
  assert(hcheck:checkSumCtor ops env1 env1(cv_name(InductiveBlocks.ms_cvT ms))(ctxLps ctx)(ctxNumParams ctx)0(ctxSort ctx)
    (InductiveBlocks.levelIsProp(ctxSort ctx))(InductiveBlocks.bs_large p)cv nf former=ret(cv,sorts)).
  { rewrite hlps,hnp,context_sort,<-prop_flag;exact hctor. }
  assert(hfit:HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)ps).
  { eapply(SourceStructureParameters.constructor_fit C M H env env1 old first psi ops rawp p isRec cvs ctx holes
      block_run context_run growth(types0 psi)(equal psi)(types1 psi)m former hcv _ _ _ _ _ _ cv nf cv sorts hcheck base ps).
    unfold AcceptedMotiveRange.parameters in hpf;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hcv)in hpf;exact hpf. }
  assert(hin:In(cv,nf)(concat ctors)).
  { apply in_concat;exists[(cv,nf)];split;[exact(nth_error_In _ _ hcs)|left;reflexivity]. }
  assert(annotated:forall r,r<k->forall d,In d(data r)->SourceFramedReading.On env1 first psi
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)k(u psi)ids(HoleMonotonicity.consList ps base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { intros r hr d hd;eapply GeneralBlockReadings.annotated with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(sized:forall r,r<k->forall d,In d(data r)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env1 psi(w psi)
    (MemberHoleFrames.accRel C M H cval env1 psi(w psi)k(u psi)ids(HoleMonotonicity.consList ps base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d))).
  { intros r hr d hd;eapply GeneralBlockReadings.sized with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(checked:forall r,r<k->forall d,In d(data r)->FlatBlockAccessibility.DatumChecked ops env1 ctx d).
  { intros r hr d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment r d hd). }
  assert(arity:forall r name,nth_error(ctxNames ctx)r=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids r)).
  { eapply GeneralBlockReadings.arity with(decl:=decl);eassumption. }
  destruct(SourceCarrierShape.presentation C M H env1 first psi ops ctx(w psi)(u psi)ids(HoleMonotonicity.consList ps base)data
    (normal psi)checked annotated sized arity OccChoice TupleExt TreeMeta m(TupleTowers.tupW C M(u psi m)[])major hm
    ltac:(apply(MemberHoleFrames.indices_fit C M H cval env1 psi(u psi)ids(HoleMonotonicity.consList ps base)m[]);rewrite hidx;exact I)
    hcarrier)as[j[xs[[hj[hnormal hindex]]hinject]]].
  pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m[(cv,nf)]hcs)as hgroup.
  destruct(singleton _ _ _ _ _ _ _ hgroup)as[recorded[d[hdata hmatch]]].
  change(data m=[d])in hdata.
  unfold FlatBlockAccessibility.fields in hj,hnormal;rewrite hdata in hj,hnormal;cbn[map length]in hj.
  assert(hj0:j=0)by lia;subst j;cbn[map nth]in hnormal.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)
    as[heq[hchecked[bs[leaf[pfvs[ptail[tfvs[ttail[fvs[rest[hstrip more]]]]]]]]]]].
  destruct(AcceptedMinorReadings.strip_split _ _ _ _ _ hstrip)as[rawps[rawbody[rawfields[hrawps hrawfields]]]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)as hcanon.
  rewrite hrawps in hcanon;inversion hcanon;subst rawps.
  assert(applications:FormerReplacementReading.FormerApplications cval env1 psi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval env1 psi ctx(w psi)(u psi)ids data(HoleMonotonicity.consList ps base))).
  { eapply GeneralBlockReadings.former_apps with(sourceNp:=sourceNp)(decl:=decl)(cv:=cv)(nf:=nf);eassumption. }
  assert(hrawfit:HoleMonotonicity.SpineFit cval env1 psi(HoleMonotonicity.consList ps base)rawfields xs).
  { refine(SourceRawConstructorPayload.fit C M H env1 first psi ops ctx(w psi)(u psi)ids data base ps(normal psi)
      p cvs holes context_run hps cv nf recorded d hchecked _ hmatch _ applications _ rawbody rawfields leaf hrawps hrawfields xs hnormal).
    - eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption.
    - apply(annotated m hm d);rewrite hdata;left;reflexivity. }
  assert(extension:SourceModelExtension.Holds env1 cval out(em_cval final)).
  { exact(GeneralBlockReadings.first_extension C M H env old mode fuel rawp q out result). }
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
  - pose proof(GeneralConstructedFields.old_extension C M H env old ops rawp q out result)as ext.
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
End GeneralBlockProjection.
Print Assumptions GeneralBlockProjection.new_entry.
Print Assumptions GeneralBlockProjection.installed.
