(** The exact generated stored RHS agrees with the constructed graph for a
    certified constructor telescope, in every accepted elimination regime.
    Constructor field fitting and the actual result index are the semantic
    outputs of case-three certificates. The singleton decoder condition is
    derived from accepted constructor/recursor guards, not supplied here.
    This theorem covers proof-valued constructor injections without assuming
    nonpoint major arguments or injectivity of Prop constructors. *)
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
From ConLeche Require Import SourceAcceptedLargeGraph SemanticTelescopeSpine.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCertifiedInstalledRule.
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
Theorem fits:forall i rcv major rhss m values is x,
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  length values=length(FlatTelescopeAccessibility.readFields 0 pre)->length is=length(ids m)->
  SpineModel.Slots(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))(values++is++[x])->
  SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))(values++is++[x])<>pt->
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values /\
  HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is /\
  x ∈ˢ P.app C M(FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is).
Proof.
  intros i rcv major rhss m values is x hout hmember hm hlen hilen hslots hne.
  assert(hchecked:forall q,q<k->forall d,In d(data q)->FlatBlockAccessibility.DatumChecked ops env1 ctx d).
  { intros q hq d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment q d hd). }
  assert(hslot:forall q j d,q<k->nth_error(data q)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots q j)).
  { eapply AcceptedMinorModel.slots_checked with(ctors:=ctors)(outs:=outs)(g:=g)(initial:=initial)(cvs:=cvs);eassumption. }
  assert(hctx:ctxLps ctx=InductiveBlocks.blockLps p)by(exact(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
  pose proof(SourceInstalledRecursorEntry.constant_read C M H env1 env2 env3 model1 model2 model3 ops p block ctx g pre isorts ids dss base ctors slots
    (readClasses rd)gens envR out installed pins types_run rules_run hctx prefix_eq elim_eq(pds m)(declared m hm)
    sort_declared indices_declared normal_frame hchecked framed arity hslot i rcv major rhss m hout hmember hm phi base)as hread.
  assert(hmem:value phi m ∈ˢ FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m).
  { eapply SourceAcceptedLargeGraph.graph_value_mem with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(rd:=rd)(ms:=ms)(formerTys:=formerTys)(initial:=initial)(outs:=outs)(sortss:=sortss)(prop:=prop)(large:=large)
      (checkedMembers:=checkedMembers)(checkedSorts:=checkedSorts)(nested:=nested)(block:=block)(generated:=generated);
      try eassumption;exact(normal phi). }

  unfold ST in hread,hslots,hne;rewrite hread in hslots,hne.
  destruct(SemanticTelescopeSpine.recursor_fit C M H cval1 env1 phi cval2 env2 ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m(value phi m)values is
    x hlen hilen hmem hslots hne)as[hvalues[hindices hmajor]].
  split;[exact hvalues|split;assumption].
Qed.

Theorem certified_rule:forall i rcv major rhss m j cv nf xs values is,
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  nth_error(majorCtors major)j=Some(cv,nf)->
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is->
  ConstructorDecoding.Fit C M H cval1 env1 phi(u phi)
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values)
    m(TupleTowers.tupW C M(u phi m)is)j xs->
  IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M
    (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is)->
  exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
  rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
  SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
    (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
  SpineModel.apps(interp cval3 env3 phi base(rr_rhs rule))(values++xs).
Proof.
  intros i rcv major rhss m j cv nf xs values is hout hmember hm hctor hv his hfit hmem.
  assert(hcc:classesCtors ops env2 p(map cv_type cvs)rd(genClasses g)0(genClasses g)=ret(genCtors g))by(rewrite gen_classes;exact classctors_run).
  destruct(InstalledRuleSelection.own_rule ops env2 envR p block g rd(map cv_type cvs)(readClasses rd)gens out pins types_run rules_run hcc
    i rcv major rhss m j cv nf hout hmember hctor)
    as[c[rc[incoming[x[rhs[rule hselection]]]]]].
  destruct hselection as[hrc[hcl[htype[hmajor[htarget[hlevels hselection]]]]]].
  destruct hselection as[hxpos[hclass[hrhs[hgen[hchecked[hrule hselection]]]]]].
  destruct hselection as[hrname[hrnf[hrnp[hrrhs hfire]]]].
  assert(hown:majorMember(nth c ms defaultMajor)=Some m)by(rewrite <-gen_classes,<-hmajor;exact hmember).
  assert(hcb:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hown by assumption;discriminate]. }
  pose proof(proj1(Forall_forall _ _)own _ (nth_In ms defaultMajor hcb)m hown)as[_[_[_[_[_[hcsrc _]]]]]].
  assert(hcs:nth_error ctors m=Some(nth m ctors[]))by(apply nth_error_nth';rewrite ctor_count;exact hm).
  assert(hcv:nth_error(nth m ctors[])j=Some(cv,nf))by(rewrite <-hcsrc,<-gen_classes,<-hmajor;exact hctor).
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ alignment m _ hcs)as[os[ds[hos[hds htriple]]]].
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ htriple j(cv,nf)hcv)as[recorded[d[hrecorded[hd hdatum]]]].
  assert(hdatumpos:nth_error(data m)j=Some d)by(rewrite(nth_error_nth _ _ []hds);exact hd).
  assert(hall:In(cv,nf)(concat ctors))by(apply in_concat;exists(nth m ctors[]);split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hcv)]).
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m _ hcs))j cv nf hcv)as[sorts[hsorts hctorcheck]].
  assert(hfind:InductiveBlocks.findNameIdx(ctxNames ctx)(nth m(ctxNames ctx)NAnon)=Some m)by(exact(ConstructorBatchFacts.findNameIdx_nth _ names_unique m hm)).
  pose proof(levels cv nf hall)as hlevelsCtor.
  assert(hi:TupleTowers.tupW C M(u phi m)is ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m)by(exact(MemberHoleFrames.indices_fit C M H cval1 env1 phi(u phi)ids _ m is his)).
  assert(hdec:ConstructorDecoding.Dec C M H cval1 env1 phi(w phi)k(u phi)
    (MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (UnionRecursion.tagged C M m(TupleTowers.tupW C M(u phi m)is)(IndexedConstructors.injection C M(w phi)j xs))(m,(j,xs))).
  { split;[exact hm|exists(TupleTowers.tupW C M(u phi m)is);split;[exact hi|split;[exact hfit|reflexivity]]]. }
  destruct hfit as[hj[hfields hidx]].
  assert(hfs:nth_error(FlatBlockAccessibility.fields ctx data m)j=Some(FlatBlockAccessibility.normalFields ctx d))
    by(unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hdatumpos;reflexivity).
  rewrite(nth_error_nth _ _ []hfs)in hfields.
  assert(hprefix:ConstructorU4Slots.FieldsScoped 0 pre)by(exact(GeneratedPrefixClosed.checked_prefix_scope ops env2 g _ rc incoming c rcv pre prefix_run prefix_eq source_closed htype)).
  assert(happs:FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)
      (FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values))).
  { exact(AcceptedPrefixApplications.applications C M H env0 env1 env2 model0 model1 cval2 phi ops rawp p isRec cvs ctx holes
      g pre isorts ids data base block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
      sort_declared indices_declared metadata assignments values hv). }
  assert(hentry:In(FlatRecordedData.record ctx(cv,nf)d)table).
  { exact(RecordedMinorSelection.block_entry ctx ctors dss m _ ds j(cv,nf)d hcs hds hcv hd). }
  assert(hsubset:forall e,In e(majorNfs(nth c ms defaultMajor))->In e table).
  { intros e he;exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ normals_run _ (nth_In ms defaultMajor hcb)e he). }
  pose proof(RecordedMinorSelection.table_unique _ _ _ _ _ _ _ alignment unique)as htableunique.
  rewrite gen_classes in hclass.
  destruct(ClassCtorFacts.classCtorOf_walked _ _ _ _ _ _ _ _ _ table(FlatRecordedData.record ctx(cv,nf)d)hclass hsubset htableunique hentry eq_refl)as[hvx[hnx hwalk]].
  assert(hresolved:GeneratedMinorResolution.Resolves env1(ctorWalked x)).
  { destruct(AcceptedConstructorReturn.accepted_block_return p cvs(Env_find env1)ctx holes context_run ops env1 env1 cv nf _
      _ m(length(ids m))(ctxSort ctx)prop large cv sorts recorded d hlevelsCtor hfind hctorcheck hdatum)as[ty[hhead har]].
    destruct(ctor_support cv nf hall)as[hp hi' hfs' hrs].
    eapply RecordedMinorResolution.walked_resolve with(table:=table)(ctx:=ctx)(d:=d)(i:=ctxNumParams ctx+m)(ty:=ty);try eassumption.
    - intros name hin;apply In_nth_error in hin as[q hq];destruct(metadata q name hq)as[ci[hci hlevels']];unfold BlockInstallation.resolved;rewrite hci;reflexivity.
    - apply Forall_forall;intros e he;apply In_nth_error in he as[q hq];destruct(BlockParameterValues.blockNestCtx_params _ _ _ _ _ context_run q e hq)as[ty' ->];reflexivity.
    - apply(hfs' m hm);unfold FlatBlockAccessibility.fields;apply in_map;exact(nth_error_In _ _ hdatumpos).
    - assert(hr:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx d))
        by(unfold FlatBlockAccessibility.results;rewrite nth_error_map,hdatumpos;reflexivity).
      rewrite <-(nth_error_nth _ _ []hr);exact(hrs m hm j). }
  assert(hmatches:Forall2(GeneratedSlotModel.Matches ctx ids d(genClasses g))(GeneratedSlotList.rows x)(slots m j)).
  { rewrite gen_classes;exact(source_slots m j d hm hdatumpos c _ cv nf recorded x hcs hcv hown hdatum hclass). }
  assert(hrec:exists recname,classRecOf(readClasses rd)gens c=Some recname).
  { apply(InstalledRuleSelection.classRecOf_exists _ _ i c hcl);destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ types_run)as[hlen _];
      rewrite hlen;apply nth_error_Some;rewrite hrc;discriminate. }
  destruct hrec as[recname hrec].
  assert(hgrowth:EnvironmentGrowth.Grows env1 cval1 env3 cval3)by(eapply EnvironmentGrowth.grows_trans;eassumption).
  assert(hownG:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))(genClasses g))by(rewrite gen_classes;exact own).
  assert(hclassG:classCtorOf ops env2 p(map cv_type cvs)rd(genClasses g)c(cv,nf)=ret x)by(rewrite gen_classes;exact hclass).
  assert(hmemberG:majorMember(nth c(genClasses g)defaultMajor)=Some m)by(rewrite gen_classes;exact hown).
  assert(hcoverageG:ClassMajorFacts.Coverage k(genClasses g))by(rewrite gen_classes;exact coverage).
  pose proof(SourceInstalledRuleRHS.rhs_step C M H env1 env2 env3 model1 model2 model3 ops p block ctx g pre isorts ids dss base ctors slots
    (readClasses rd)gens envR out installed pins types_run rules_run context_levels prefix_eq elim_eq(pds m)(declared m hm)
    sort_declared indices_declared normal checked framed arity slot_checks phi cvs(Env_find env1)holes values context_run gen_params gen_np prefix_run hv
    hgrowth(annotated values hv)happs hownG m j d xs c x cv nf _ recorded _ _ prop large cv sorts rd recname rhs
    hm hdatumpos hcs hcv hfind hlevelsCtor hctorcheck hdatum hclassG hmemberG gen_slots hcoverageG hmatches hwalk hresolved hrec hgen
    (proj1(proj2 hchecked))hprefix growth23 hfields)as hrhsvalue.
  exists rule;split;[exact hrule|split;[exact hrname|split;[exact hrnf|split;[exact hfire|rewrite hrrhs]]]].
  pose proof(SourceInstalledRecursorEntry.constant_read C M H env1 env2 env3 model1 model2 model3 ops p block ctx g pre isorts ids dss base ctors slots
    (readClasses rd)gens envR out installed pins types_run rules_run context_levels prefix_eq elim_eq(pds m)(declared m hm)
    sort_declared indices_declared normal_frame checked framed arity slot_checks i rcv major rhss m hout hmember hm phi base)as hrecvalue.
  unfold ST in hrecvalue|-*;rewrite hrecvalue.
  transitivity(RecursiveMinor.step C M H cval1 env1 phi ctx(w phi)(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data slots
    (FrozenBlockRecursor.minors C M(BlockPrefixPositions.minorPos g ctors)values)(m,(j,xs))
    (P.graph C(FrozenBlockRecursor.recursor C M H cval1 env1 phi ctx(w phi)(u phi)ids data base(Level_eval phi(genElim g))
      (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots values)
      (RecursiveHypothesis.pred C M H cval1 env1 phi ctx(w phi)(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data(m,(j,xs))))).
  - eapply SourceAcceptedLargeGraph.full_rule with(ops:=ops)(env0:=env0)(model0:=model0)(model1:=model1)
      (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)
      (ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)
      (formerTys:=formerTys)(checkedMembers:=checkedMembers)(checkedSorts:=checkedSorts)(nested:=nested)(block:=block)
      (generated:=generated);try eassumption.
    exact(normal phi).
  - symmetry;exact hrhsvalue.
Qed.
End Minor.
End SourceCertifiedInstalledRule.
Print Assumptions SourceCertifiedInstalledRule.fits.
Print Assumptions SourceCertifiedInstalledRule.certified_rule.
