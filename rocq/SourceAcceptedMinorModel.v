(** Uniform minor typing for the frozen graph. Actual source list runs
    select each constructor/minor, while installed values and source
    parameter comparison supply its interpretation. No minor-membership,
    constructor-reading or former-application conclusion is a premise. *)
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
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots SourceFramedReading SourceSelectedMinor SourceFrozenRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAcceptedMinorModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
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
Hypothesis normal:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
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
Lemma own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Proof.
  apply(ClassOwnMetadata.classesNfs_own ops env2 p(map cv_type cvs)table initial ms ctors(ctxParams ctx));
    [exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes_run)|exact normals_run].
Qed.
Lemma coverage:ClassMajorFacts.Coverage k ms.
Proof.
  assert(hk:k=InductiveBlocks.blockK p).
  { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames;rewrite length_map;reflexivity. }
  rewrite hk,(BlockPrefixPositions.coverage_member_map _ ms initial
    (ClassMajorFacts.classesNfs_memberMap _ _ _ _ _ _ _ normals_run)).
  exact(ClassMajorFacts.checked_coverage _ _ _ _ _ _ _ classes_run).
Qed.
Lemma checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env1 ctx d.
Proof. intros m hm d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment m d hd). Qed.
Theorem members:forall values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m j d,m<k->nth_error(data m)j=Some d->BlockPrefixBindings.minors(P.pt C M)g ctors values m j ∈ˢ
  RecursiveMinor.minorType C M H cval1 env1 phi ctx(w phi)(u phi)ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data slots
    (FlatRecursor.bound C M H ids(BlockPrefixBindings.motives(P.pt C M)g values))m j d.
Proof.
  intros values hv m j d hm hd.
  destruct(RecordedMinorSelection.datum_selection ops env1 env2 ctx holes p ctors outs dss(map cv_type cvs)rd ms(genCtors g)
    alignment classctors_run own coverage unique m j d hm hd)as[c[cs[cv[nf[recorded[x[pos[ihs[hc[hcs[hcv[hmatch[htable[hclass[hminor[hin huniq]]]]]]]]]]]]]]]].
  assert(hall:In(cv,nf)(concat ctors)).
  { apply in_concat;exists cs;split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hcv)]. }
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ctor_runs m cs hcs))j cv nf hcv)as[sorts[hsorts hctor]].
  destruct(ctor_values m cs hcs j cv nf hcv)as[hfound hassigned].
  assert(hformer:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';rewrite(AcceptedPrefixApplications.member_count env0 env1 ops rawp p isRec cvs ctx holes block_run context_run);exact hm. }
  assert(hps:firstn(ctxNumParams ctx)(firstn(genNumParams g+pos)values)=firstn(ctxNumParams ctx)values).
  { rewrite firstn_firstn,Nat.min_l by(rewrite gen_np;lia);reflexivity. }
  assert(happs:FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
      (HoleMonotonicity.consList(firstn(ctxNumParams ctx)(firstn(genNumParams g+pos)values))base))).
  { rewrite hps;exact(AcceptedPrefixApplications.applications C M H env0 env1 env2 model0 model1 cval2 phi ops rawp p isRec cvs ctx holes
      g pre isorts ids data base block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
      sort_declared indices_declared metadata assignments values hv). }
  eapply SourceSelectedMinor.computed_minor_member with
    (initialenv:=env0)(initialmodel:=model0)(rawp:=rawp)(isRec:=isRec)
    (env0:=env1)(c:=c)(pos:=pos)(x:=x)(ihmeta:=ihs)(p:=p)(cvs:=cvs)(holes:=holes)(ms:=ms)(rd:=rd)
    (tys:=map cv_type cvs)(table:=table)(cv:=cv)(nf:=nf)(recorded:=recorded)(pre:=pre)
    (name:=nth m(ctxNames ctx)NAnon)(sort:=ctxSort ctx)(prop:=prop)(large:=large)(out:=cv)(sorts:=sorts)
    (former:=nth m cvs InductiveBlocks.defaultCV)(cs:=cs);try eassumption.
  - exact(ClassMotiveOrder.checked_ordered _ _ _ _ _ _ _ classes_run).
  - exact coverage.
  - exact own.
  - intros e he;apply(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ normals_run(nth c ms defaultMajor));[|exact he].
    apply nth_In;destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hc by assumption;discriminate].
  - exact(RecordedMinorSelection.table_unique _ _ _ _ _ _ _ alignment unique).
  - exact(source_slots m j d hm hd c cs cv nf recorded x hcs hcv hc hmatch hclass).
  - exact(ConstructorBatchFacts.findNameIdx_nth _ names_unique m hm).
  - exact(levels cv nf hall).
  - exact(ctor_support cv nf hall).
  - exact(ctor_declared cv nf hall).
  - exact checked.
  - rewrite hps;exact(annotated values hv).
  - rewrite hps;exact(index_props values hv).
Qed.
Lemma rows_checked:forall d rows ss,Forall2(GeneratedSlotModel.Matches ctx ids d ms)rows ss->
  Forall(RecursiveMinor.SlotOk ctx ids d)ss.
Proof.
  intros d rows ss hr;induction hr;[constructor|constructor;[|exact IHhr]].
  destruct H0 as[[_[hslot _]]_];exact hslot.
Qed.
Theorem slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Proof.
  intros m j d hm hd.
  destruct(RecordedMinorSelection.datum_selection ops env1 env2 ctx holes p ctors outs dss(map cv_type cvs)rd ms(genCtors g)
    alignment classctors_run own coverage unique m j d hm hd)as[c[cs[cv[nf[recorded[x[pos[ihs[hc[hcs[hcv[hmatch[htable[hclass[hminor[hin huniq]]]]]]]]]]]]]]]].
  exact(rows_checked d _ _(source_slots m j d hm hd c cs cv nf recorded x hcs hcv hc hmatch hclass)).
Qed.
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Lemma motives_typed:forall values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->forall m i x,m<k->
  i ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m->
  x ∈ˢ P.app C M(CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m)i->
  FlatRecursor.motive C M H ids(BlockPrefixBindings.motives(P.pt C M)g values)m i x ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros values hv m i x hm hi hx.
  eapply AcceptedMotiveModel.range with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
    (holes:=holes)(ctors:=ctors)(rd:=rd)(ms:=ms)(tys:=formerTys)(initial:=initial)(table:=table);try eassumption.
  exact(index_props values hv).
Qed.
Hypothesis sized:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Hypothesis regime:Level_eval phi(genElim g)=0 \/ w phi<>0.
(** The trust parameters above are the existing explicit classical
    accessibility metatheory. They are not primitive set-model laws. *)
Theorem graph_value_mem:forall m,m<k->
  FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m ∈ˢ
  FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m.
Proof.
  exact(SourceFrozenRecursor.value_mem C M H env1 model1 cval2 env2 phi ops ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots normal checked annotated sized arity
    OccChoice TupleExt TreeMeta slots_checked motives_typed members regime index_props).
Qed.
Theorem stored_value_mem:forall c m ty,majorMember(nth c ms defaultMajor)=Some m->m<k->
  classGenRecTy g c=Some ty->genPrefix g=pre->ConstructorU4Slots.FieldsScoped 0 pre->
  FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m ∈ˢ interp cval2 env2 phi base ty.
Proof.
  intros c m ty hc hm ht hp hsc.
  assert(hsig:interp cval2 env2 phi base ty=FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m).
  { eapply AcceptedMotiveModel.signature with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(rd:=rd)(ms:=ms)(tys:=formerTys)(initial:=initial)(table:=table);eassumption. }
  rewrite hsig;exact(graph_value_mem m hm).
Qed.
End Minor.
End SourceAcceptedMinorModel.
Print Assumptions SourceAcceptedMinorModel.members.
Print Assumptions SourceAcceptedMinorModel.graph_value_mem.
Print Assumptions SourceAcceptedMinorModel.stored_value_mem.
