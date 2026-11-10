(** The accepted K shortcut satisfies the actual generated stored rule
    for every member of its carrier, including the proof point. Its unique
    nullary decoder is derived from the emitted capability and checked
    retained constructor data; no NonpointMajor premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FormerCheckFacts BlockHoleFacts CtorReturn FieldInvariants CurriedFormerInstall CurriedConstructorInstall
  AssignedFormerApplications AcceptedPrefixParameters AcceptedMotiveRange FormerReplacementReading
  AcceptedSelectedMinor AcceptedPrefixApplications RecordedMinorSelection AcceptedRecursorStages
  BlockRecCheck FlatRecordedData ConstructorBatchFacts ConstructorGroupFacts CtorDataExtraction
  ClassOwnMetadata ClassMajorFacts ClassMotiveOrder ClassCtorFacts ClassFieldBounds
  BlockPrefixPositions BlockPrefixBindings GeneratedSlotList GeneratedSlotModel RecursiveMinor FlatRecursor TupleTower
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots AcceptedMinorModel SpineModel ConstructorDecoding IndexedCtor UnionRec RecursiveHypothesis
  AcceptedGraphRule InstalledRuleRHS InstalledRecursorEntry InstalledRuleSelection PositiveConstructorDecode
  GeneratedRecursorLevels GeneratedPrefixClosed ClassInputClosed FlatTableClosed AcceptedPrefixScope InductiveStageScopes
  SourceScopes GeneratedMinorResolution RecordedMinorResolution ClassCtorFacts BlockParameterValues BlockRecursorFacts
  GrowingReading RecursorBatchFacts AcceptedCtorReturn SourceFrame SourceFramedReading SourceFlatTableClosed SourcePositiveConstructorDecode SourceInstalledRuleRHS SourceInstalledRecursorEntry SourceFrozenRecursor SourceAcceptedMinorModel SourceAcceptedLargeGraph.
From ConLeche Require Import SourceAcceptedLargeGraph SemanticTelescopeSpine SourceCertifiedInstalledRule SourceNullaryDecode StoredKLinks UnitlikeFieldShape FieldWalkFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceKInstalledRule.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation cval2:=(em_cval model2).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(pds m)m.
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)(prop large:bool)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation table:=(FlatRecordedData.block ctx ctors dss).
Local Abbreviation ctorParams cv:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis unique:NoDup(map(fun ca=>cv_name(fst ca))(concat ctors)).
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis ctor_support:forall cv nf,In(cv,nf)(concat ctors)->ResolvedBlockValues.Support env1 ctx ids data(ctorParams cv).
Hypothesis ctor_declared:forall cv nf,In(cv,nf)(concat ctors)->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(ctorParams cv).
Hypothesis ctor_values:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\ forall psi,
  cval2(cv_name cv)psi=CurriedConstructorInstallation.curried C M H cval1 env1 psi ctx(w psi)(u psi)ids data base(ctorParams cv)m j.
Hypothesis defeq_current:forall dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis normal:forall psi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 psi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal(fun _=>0)dep e nf hr hf)). Qed.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis annotated:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env1 model1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Hypothesis source_slots:forall m j d,m<k->nth_error(data m)j=Some d->forall c cs cv nf recorded x,
  nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
  classCtorOf ops env2 p(map cv_type cvs)rd ms c(cv,nf)=ret x->
  Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(slots m j).
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis sized:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).

Variables(env3:Env)(model3:EnvModel env3)(block:list ConstantInfo)(gens:list ConstantVal)(envR:Env)
  (out:list(ConstantVal*(TargetMajor*list Expr))).
Local Abbreviation cval3:=(em_cval model3).
Local Abbreviation ks:=(GeneratedRecursorLevels.params p).
Local Abbreviation value psi m:=(FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 psi ctx(w psi)(u psi)ids data base
  (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval psi(genElim g))(BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m).
Local Abbreviation info i entry:=(CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules(Env_find env2)(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry)))).
Hypothesis installed:forall i entry,nth_error out i=Some entry->Env_find env3(cv_name(fst entry))=Some(info i entry) /\
  forall psi,cval3(cv_name(fst entry))psi=value psi(InductiveBlocks.recTgtAt p i).
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2 envR g(classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out.
Hypothesis growth23:EnvironmentGrowth.Grows env2 cval2 env3 cval3.
Hypothesis env2_exact:env2=InductiveBlocks.consBlockCtors(InductiveBlocks.bs_nP p)ctors env1.
Hypothesis scopes0:SourceScopes.Scoped env0.
Hypothesis ctor_count:length ctors=k.
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis elim_eq:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Lemma checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env1 ctx d.
Proof. intros m hm d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment m d hd). Qed.
Lemma own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Proof.
  apply(ClassOwnMetadata.classesNfs_own ops env2 p(map cv_type cvs)table initial ms ctors(ctxParams ctx));
    [exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes_run)|exact normals_run].
Qed.
Lemma coverage:ClassMajorFacts.Coverage k ms.
Proof.
  assert(hk:k=InductiveBlocks.blockK p).
  { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames;rewrite length_map;reflexivity. }
  rewrite hk,(BlockPrefixPositions.coverage_member_map _ ms initial(ClassMajorFacts.classesNfs_memberMap _ _ _ _ _ _ _ normals_run));
    exact(ClassMajorFacts.checked_coverage _ _ _ _ _ _ _ classes_run).
Qed.
Lemma slot_checks:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Proof. eapply AcceptedMinorModel.slots_checked with(ctors:=ctors)(outs:=outs)(g:=g)(initial:=initial)(cvs:=cvs);eassumption. Qed.
Lemma context_levels:ctxLps ctx=InductiveBlocks.blockLps p.
Proof. exact(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))). Qed.
Lemma source_closed:GeneratedPrefixClosed.SourceClosed g.
Proof.
  assert(h1:SourceScopes.Scoped env1)by(exact(InductiveStageScopes.formers _ _ _ _ _ _ _ scopes0 block_run)).
  assert(h2:SourceScopes.Scoped env2).
  { rewrite env2_exact;apply InductiveStageScopes.constructors_cons;[exact h1|].
    apply Forall_forall;intros cs hc;apply In_nth_error in hc as[m hm];
      exact(InductiveStageScopes.checked_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hm)). }
  destruct(AcceptedPrefixScope.former_closed _ _ _ _ _ _ _ block_run)as[hlen hcv].
  destruct(AcceptedPrefixScope.params_closed _ _ _ _ _ context_run hcv)as[hparams _].
  assert(ht:Forall(fun e=>GeneratedPrefixClosed.Closed(nfType e))table).
  { apply(SourceFlatTableClosed.block_closed_bounded env1 ops ctx holes normal_frame hparams ctors outs dss alignment);
      [destruct(ConstructorDataExtraction.triple_lengths _ _ _ _ _ _ _ alignment);lia|exact framed]. }
  exact(AcceptedPrefixScope.source_closed ops env0 env1 env2 rawp p isRec cvs ctx holes ctors ids(ctxSort ctx)prop large sortss rd initial ms table g formerTys
    block_run context_run ctor_runs h1 h2 classes_run normals_run classctors_run former_types ht gen_classes gen_params gen_slots gen_types).
Qed.
Variables(checkedMembers:list(InductiveBlocks.MemberShape*ConstantVal))(checkedSorts:list(list(list Level)))
  (nested:bool)(generated:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p checkedMembers=ret(ctors,checkedSorts).
Hypothesis members_shape:map fst checkedMembers=InductiveBlocks.bs_members p.
Hypothesis gen_run:genRecCheck ops env2 p nested(ctxParams ctx)table rd initial cvs block=ret generated.
Hypothesis large_flag:large=InductiveBlocks.bs_large p.
Hypothesis infer_current:forall psi dep e ty,opInfer ops env1 dep e=ret ty->SourceClaims.Full env1 model1 psi dep e ty.
Hypothesis sort_current:forall psi dep ty l,opEnsureSort ops env1 dep ty=ret l->SourceClaims.Red env1 model1 psi dep ty(ESort l).
Theorem k_rule:forall i rcv major rhss m cv values is x,
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  nth_error(majorCtors major)0=Some(cv,0)->caps_ruleK(InductiveBlocks.blockCapsAt p m isRec)=true->
  length values=length(FlatTelescopeAccessibility.readFields 0 pre)->length is=length(ids m)->
  SpineModel.Slots(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))(values++is++[x])->
  SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))(values++is++[x])<>pt->
  exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)0=Some rule /\
    rr_ctor rule=cv_name cv /\rr_nfields rule=0 /\rr_fire rule=FirePlain /\
    SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))(values++is++[x])=
    SpineModel.apps(interp cval3 env3 phi base(rr_rhs rule))values.
Proof.
  intros i rcv major rhss m cv values is x hout hmember hm hctor hk hlen hilen hslots hne.
  assert(hfits:HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values /\
    HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is /\
    x ∈ˢ P.app C M(FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is)).
  { eapply SourceCertifiedInstalledRule.fits with(env0:=env0)(model0:=model0)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)
      (formerTys:=formerTys)(checkedMembers:=checkedMembers)(checkedSorts:=checkedSorts)(nested:=nested)(block:=block)(generated:=generated)
      (i:=i)(major:=major)(rhss:=rhss);try eassumption. }
  destruct hfits as[hv[his hx]].
  assert(hfs:FlatBlockAccessibility.fields ctx data m=[[]]).
  { destruct(StoredKLinks.block_caps p m isRec hk)as[hk1[hp[c0 hc0]]].
    pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))as hnames.
    assert(hml:m<length(InductiveBlocks.bs_members p)).
    { rewrite hnames in hm;unfold InductiveBlocks.memberNames in hm;rewrite length_map in hm;exact hm. }
    assert(hrows:ctors=map InductiveBlocks.ms_ctors(InductiveBlocks.bs_members p)).
    { rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),<-members_shape,map_map;reflexivity. }
    assert(hrow:nth_error ctors m=Some[(c0,0)]).
    { assert(hms:nth_error(InductiveBlocks.bs_members p)m=Some(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))by(apply nth_error_nth';exact hml).
      rewrite hrows,nth_error_map,hms;cbn[option_map];rewrite hc0;reflexivity. }
    pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m[(c0,0)]hrow)as hmatch.
    unfold ConstructorBatchFacts.outputs,ConstructorBatchFacts.data in hmatch.
    inversion hmatch as[|ca result d cs os ds hd htail];subst;inversion htail;subst.
    destruct hd as[hchecked[hnf rest']];cbn[snd]in hnf.
    pose proof(proj2(proj2(ConstructorFieldWalk.fieldsD_lengths ops env1 ctx[]_ _ _ _ _ _ _(proj1 hchecked))))as hnorm.
    rewrite hnf in hnorm;apply length_zero_iff_nil in hnorm.
    assert(hdata:nth m dss[]=[d])by congruence.
    unfold FlatBlockAccessibility.fields,FlatBlockAccessibility.normalFields;rewrite hdata;cbn[map];rewrite hnorm;reflexivity. }
  assert(hi:TupleTowers.tupW C M(u phi m)is ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m)
    by(exact(MemberHoleFrames.indices_fit C M H cval1 env1 phi(u phi)ids _ m is his)).
  pose proof(SourceNullaryDecode.nullary C M H env1 model1 phi ops ctx(w phi)(u phi)ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data(normal phi)checked(annotated values hv)(sized values hv)arity
    OccChoice TupleExt TreeMeta m(TupleTowers.tupW C M(u phi m)is)x hm hi
    ltac:(rewrite hfs;reflexivity)ltac:(rewrite hfs;reflexivity)hx)as hdecode.
  destruct hdecode as[hm'[idx'[hi'[hfit he]]]];cbn[fst snd]in hfit,he.
  apply(UnionRecursion.tagged_inj C M H)in he as[hmm[hii hxval]];subst idx'.
  rewrite hxval in hx|-*.
  assert(hresult:exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)0=Some rule /\
    rr_ctor rule=cv_name cv /\rr_nfields rule=0 /\rr_fire rule=FirePlain /\
    SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
      (values++is++[IndexedConstructors.injection C M(w phi)0[]])=
    SpineModel.apps(interp cval3 env3 phi base(rr_rhs rule))(values++[])).
  { eapply SourceCertifiedInstalledRule.certified_rule with(env0:=env0)(model0:=model0)(ops:=ops)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)
      (formerTys:=formerTys)(checkedMembers:=checkedMembers)(checkedSorts:=checkedSorts)(nested:=nested)(block:=block)(generated:=generated);
      try eassumption. }
  rewrite app_nil_r in hresult;exact hresult.
Qed.
End Minor.
End SourceKInstalledRule.
Print Assumptions SourceKInstalledRule.k_rule.
