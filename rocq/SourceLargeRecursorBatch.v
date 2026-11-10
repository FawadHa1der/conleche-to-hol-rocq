(** Install the complete generated recursor list in actual consBlockRecsT
    order. The current graph construction covers ordinary indexed/mutual
    members; the explicit flat_targets hypothesis excludes auxiliary
    container recursors. Source callback runs are kept in their original
    environments. Actual large-elimination guards establish the graph's
    regime. OccChoice, TupleExt and TreeMeta remain explicit metatheory
    parameters. No RHS/iota contract is asserted. *)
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
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots
  AcceptedMinorModel FrozenRecursorInvariance GeneratedDeclarationTyping EnvExtend BlockRecursorFacts GrowingReading NamedBlockRecursor RecursorBatchFacts.
From ConLeche Require Import SourceFrame SourceFramedReading SourceNamedLargeRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLargeRecursorBatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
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
Hypothesis defeq:forall phi dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall phi cv,checkConstantVal ops env0 cv=ret tt->forall rho,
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
Hypothesis defeq_current:forall phi dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall phi cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis normal:forall phi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal(fun _=>0)dep e nf hr hf)). Qed.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis annotated:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env1 model1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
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
Hypothesis sized:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(checkedMembers:list(InductiveBlocks.MemberShape*ConstantVal))(checkedSorts:list(list(list Level)))
  (nested:bool)(guardBlock:list ConstantInfo)(guardOut:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p checkedMembers=ret(ctors,checkedSorts).
Hypothesis members_shape:map fst checkedMembers=InductiveBlocks.bs_members p.
Hypothesis gen_run:genRecCheck ops env2 p nested(ctxParams ctx)table rd initial cvs guardBlock=ret guardOut.
Hypothesis gen_level:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Hypothesis large_flag:large=InductiveBlocks.bs_large p.
Hypothesis infer_current:forall psi dep e ty,opInfer ops env1 dep e=ret ty->SourceClaims.Full env1 model1 psi dep e ty.
Hypothesis sort_current:forall psi dep ty l,opEnsureSort ops env1 dep ty=ret l->SourceClaims.Red env1 model1 psi dep ty(ESort l).
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis prefix_scope:ConstructorU4Slots.FieldsScoped 0 pre.
Hypothesis infer_calls:forall phi e ty,opInfer ops env2 0 e=ret ty->SourceClaims.Full env2 model2 phi 0 e ty.
Hypothesis sort_calls:forall phi ty u,opEnsureSort ops env2 0 ty=ret u->SourceClaims.Red env2 model2 phi 0 ty(ESort u).
Variables(block:list ConstantInfo)(gens:list ConstantVal)(out:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2(classFeR p ms gens(readClasses rd)env2)g
  (classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out.
Hypothesis flat_targets:forall rc,In rc(InductiveBlocks.bs_recs p)->InductiveBlocks.rs_tgt rc<InductiveBlocks.blockK p.
Definition info i(entry:ConstantVal*(TargetMajor*list Expr)):=CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules(Env_find env2)(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry))).
Definition value i phi:=FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
  (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
  (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots(InductiveBlocks.recTgtAt p i).
Lemma source_entry:forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->exists c incoming,
  classRecTyOk ops env2 g(InductiveBlocks.blockK p)(nth i(InductiveBlocks.bs_recs p)InductiveBlocks.defaultRec)incoming c=ret cv /\
  majorMember(nth c ms defaultMajor)=Some(InductiveBlocks.recTgtAt p i) /\ InductiveBlocks.recTgtAt p i<k.
Proof.
  intros i cv major rhss hi.
  destruct(proj2(proj2(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ types_run rules_run))i cv major rhss hi)
    as[rc[incoming[c[hrc[hcl[ht hm]]]]]].
  assert(he:nth i(InductiveBlocks.bs_recs p)InductiveBlocks.defaultRec=rc)by(exact(nth_error_nth _ _ _ hrc)).
  pose proof(flat_targets rc(nth_error_In _ _ hrc))as hb.
  pose proof(proj1(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht))as htarget.
  rewrite gen_classes in htarget.
  assert(hown:majorMember(nth c ms defaultMajor)=Some(InductiveBlocks.rs_tgt rc)).
  { destruct(majorMember(nth c ms defaultMajor))eqn:hm';[rewrite htarget;reflexivity|lia]. }
  exists c,incoming;unfold InductiveBlocks.recTgtAt;rewrite he;split;[exact ht|split;[exact hown|]].
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));
    unfold InductiveBlocks.memberNames;rewrite length_map;exact hb.
Qed.
Definition Fresh env'(entries:list(ConstantVal*(TargetMajor*list Expr))):=
  NoDup(map(fun entry=>cv_name(fst entry))entries) /\
  forall entry,In entry entries->Env_find env'(cv_name(fst entry))=None.
Lemma fresh_tail:forall env' i entry entries,Fresh env'(entry::entries)->
  Fresh(mkEnv(info i entry::env_consts env')(env_tables env'))entries.
Proof.
  intros env' i entry entries[hn hf];apply NoDup_cons_iff in hn as[ha hn];split;[exact hn|].
  intros e he;assert(hne:Name_eqb(cv_name(fst entry))(cv_name(fst e))=false).
  { apply Name_eqb_neq;intro heq;apply ha;rewrite heq;apply in_map with(f:=fun e:ConstantVal*(TargetMajor*list Expr)=>cv_name(fst e))in he;exact he. }
  change((if Name_eqb(cv_name(fst entry))(cv_name(fst e))then Some(info i entry)else Env_find env'(cv_name(fst e)))=None).
  rewrite hne;apply hf;right;exact he.
Qed.
Lemma freshness:Fresh env2 out.
Proof.
  split.
  - pose proof(proj1(proj2(RecursorBatchFacts.aligned _ _ _ _ _ _ _ _ _ _ _ types_run rules_run)))as hn.
    rewrite map_map in hn;rewrite hn;exact(RecursorBatchFacts.pins_unique p block pins).
  - intros[cv[major rhss]]hin;apply In_nth_error in hin as[i hi].
    destruct(source_entry i cv major rhss hi)as[c[incoming[ht rest]]].
    destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ ht)as[_[_[_[_[_[_[hc _]]]]]]];exact(proj1 hc).
Qed.
Theorem install_one:forall i entry,nth_error out i=Some entry->forall env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env2 cval2 env'(em_cval model')->Env_find env'(cv_name(fst entry))=None->
  exists next:EnvModel(mkEnv(info i entry::env_consts env')(env_tables env')),
    EnvironmentGrowth.Grows env'(em_cval model')(mkEnv(info i entry::env_consts env')(env_tables env'))(em_cval next) /\
    forall phi,em_cval next(cv_name(fst entry))phi=value i phi.
Proof.
  intros i[cv[major rhss]]hi env' model' hg hf.
  destruct(source_entry i cv major rhss hi)as[c[incoming[ht[ho hm]]]].
  exists(SourceNamedLargeRecursor.install_after C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large slots
    gen_classes gen_slots classes_run normals_run classctors_run alignment unique names_unique
    ctor_runs levels ctor_support ctor_declared ctor_values defeq_current types_current normal framed arity annotated index_props source_slots
    formerTys gen_types former_types index_fields sized OccChoice TupleExt TreeMeta checkedMembers checkedSorts nested guardBlock guardOut groups_run members_shape gen_run gen_level large_flag infer_current sort_current prefix_eq prefix_scope infer_calls sort_calls
    c(InductiveBlocks.recTgtAt p i)(nth i(InductiveBlocks.bs_recs p)InductiveBlocks.defaultRec)incoming cv
    (tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)ho hm ht env' model' hg hf);split.
  - exact(SourceNamedLargeRecursor.growth_after C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large slots
    gen_classes gen_slots classes_run normals_run classctors_run alignment unique names_unique
    ctor_runs levels ctor_support ctor_declared ctor_values defeq_current types_current normal framed arity annotated index_props source_slots
    formerTys gen_types former_types index_fields sized OccChoice TupleExt TreeMeta checkedMembers checkedSorts nested guardBlock guardOut groups_run members_shape gen_run gen_level large_flag infer_current sort_current prefix_eq prefix_scope infer_calls sort_calls
    c(InductiveBlocks.recTgtAt p i)(nth i(InductiveBlocks.bs_recs p)InductiveBlocks.defaultRec)incoming cv
    (tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)ho hm ht env' model' hg hf).
  - exact(SourceNamedLargeRecursor.assigned_after C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large slots
    gen_classes gen_slots classes_run normals_run classctors_run alignment unique names_unique
    ctor_runs levels ctor_support ctor_declared ctor_values defeq_current types_current normal framed arity annotated index_props source_slots
    formerTys gen_types former_types index_fields sized OccChoice TupleExt TreeMeta checkedMembers checkedSorts nested guardBlock guardOut groups_run members_shape gen_run gen_level large_flag infer_current sort_current prefix_eq prefix_scope infer_calls sort_calls
    c(InductiveBlocks.recTgtAt p i)(nth i(InductiveBlocks.bs_recs p)InductiveBlocks.defaultRec)incoming cv
    (tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss)ho hm ht env' model' hg hf).
Qed.
Definition Result env'(model':EnvModel env')start entries:=
  exists final:EnvModel(consBlockRecsT(Env_find env2)p start entries env'),
    EnvironmentGrowth.Grows env'(em_cval model')(consBlockRecsT(Env_find env2)p start entries env')(em_cval final) /\
    forall i entry,nth_error entries i=Some entry->
      Env_find(consBlockRecsT(Env_find env2)p start entries env')(cv_name(fst entry))=Some(info(start+i)entry) /\
      forall phi,em_cval final(cv_name(fst entry))phi=value(start+i)phi.
Theorem install_tail:forall entries start env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env2 cval2 env'(em_cval model')->Fresh env' entries->
  (forall i entry,nth_error entries i=Some entry->nth_error out(start+i)=Some entry)->Result env' model' start entries.
Proof.
  induction entries as[|[cv[major rhss]]entries ih];intros start env' model' hg hf hp.
  - exists model';split;[constructor|intros[|i]entry hi;discriminate].
  - assert(hi:nth_error out start=Some(cv,(major,rhss)))by(replace start with(start+0)by lia;apply(hp 0);reflexivity).
    assert(hfresh:Env_find env'(cv_name cv)=None)by(apply(proj2 hf(cv,(major,rhss)));left;reflexivity).
    destruct(install_one start(cv,(major,rhss))hi env' model' hg hfresh)as[next[hstep hvalue]].
    assert(hrest:forall i entry,nth_error entries i=Some entry->nth_error out(S start+i)=Some entry).
    { intros i entry he;replace(S start+i)with(start+S i)by lia;apply(hp(S i)entry);exact he. }
    destruct(ih(S start)_ next(EnvironmentGrowth.grows_trans hg hstep)(fresh_tail env' start(cv,(major,rhss))entries hf)hrest)
      as[final[hrestgrowth hrestvalue]].
    exists final;split;[exact(EnvironmentGrowth.grows_trans hstep hrestgrowth)|].
    intros[|i]entry he.
    + cbn[nth_error]in he;inversion he;subst entry;replace(start+0)with start by lia.
      assert(hfind:Env_find(mkEnv(info start(cv,(major,rhss))::env_consts env')(env_tables env'))(cv_name cv)=Some(info start(cv,(major,rhss)))).
      { exact(Env_find_prepend_same env'(info start(cv,(major,rhss)))). }
      destruct(EnvironmentGrowth.grows_find_value hrestgrowth(cv_name cv)hfind)as[hn hv];split;[exact hn|].
      intro phi;change(em_cval final(cv_name cv)phi=value start phi);rewrite(hv phi);exact(hvalue phi).
    + replace(start+S i)with(S start+i)by lia;exact(hrestvalue i entry he).
Qed.
Theorem installed:Result env2 model2 0 out.
Proof. apply install_tail;[constructor|exact freshness|intros;assumption]. Qed.
End Minor.
End SourceLargeRecursorBatch.
Print Assumptions SourceLargeRecursorBatch.installed.
