(** Retain the actual finite slot matching evidence alongside the installed
    graph values. The ordinary installation theorem's existential witness
    alone is not enough to justify the generated recursive RHS later. *)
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
  AcceptedMinorModel FrozenRecursorInvariance GeneratedDeclarationTyping EnvExtend BlockRecursorFacts GrowingReading
  NamedBlockRecursor FiniteAcceptedSlots RecursorBatchInstall.
From ConLeche Require Import SourceFrame SourceFramedReading SourceLargeRecursorBatch SourceFiniteSlots SourceConstructedLargeRecursors SourcePrefixConditions SourceConstructorAnnotations SourceConstructorSizing
  AcceptedIndexBounds RecordedConstructorChecks ConstructorStageConditions AcceptedCrestContext ParameterContextBridge SourceVariableBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckedRecursorWitness.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(indexRows:list(list Level))(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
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
Lemma indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Proof. intros;apply AcceptedIndexBounds.level_defined. Qed.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(pds m)m.
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)(prop large:bool).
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
Hypothesis names_unique:Name_nodup(ctxNames ctx)=true.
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
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(checkedSorts:list(list(list Level)))(nested:bool)
  (guardBlock:list ConstantInfo)(guardOut:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Hypothesis gen_run:genRecCheck ops env2 p nested(ctxParams ctx)table rd initial cvs guardBlock=ret guardOut.
Hypothesis gen_level:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Hypothesis large_flag:large=InductiveBlocks.bs_large p.
Lemma members_shape:map fst(combine(InductiveBlocks.bs_members p)cvs)=InductiveBlocks.bs_members p.
Proof.
  assert(hlen:length(InductiveBlocks.bs_members p)=length cvs).
  { destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[hm rest]].
    pose proof(f_equal(@length Name)hn)as hl;unfold InductiveBlocks.memberNames in hl;rewrite !length_map in hl;rewrite hm;lia. }
  assert(hcombine:forall(xs:list InductiveBlocks.MemberShape)(ys:list ConstantVal),
    length xs=length ys->map fst(combine xs ys)=xs).
  { induction xs as[|x xs ih];intros[|y ys]hl;cbn[length]in hl;try discriminate;[reflexivity|].
    cbn[combine map];rewrite ih by lia;reflexivity. }
  apply hcombine;exact hlen.
Qed.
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
Hypothesis infer_current:forall phi d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall phi d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis index_run:checkBlockIdxSorts ops env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret indexRows.
Lemma framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros m hm d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out'[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss prop large ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  assert(hframed:ParameterContextBridge.FramedType cval1 env1(fun _=>0)
    (SourceVariableBindings.ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply AcceptedCrestContext.framed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(ids:=ids)(ctor:=cv)(nf:=nf)(recorded:=out')
      (g:=mkClassGen(ctxNumParams ctx)[][][][][]LZero[]);try eassumption;try reflexivity.
    - exact(FormerCheckFacts.name_nodup_true _ names_unique).
    - exact(types(fun _=>0)).
    - exact(infer_current(fun _=>0)).
    - exact(sort_current(fun _=>0)). }
  exact(proj1 hframed).
Qed.
Lemma annotated:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env1 model1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros phi values hv m hm d hd;eapply SourcePrefixConditions.annotated with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(prop:=prop)(large:=large)(g:=g)(pre:=pre);
    try eassumption.
  - exact(FormerCheckFacts.name_nodup_true _ names_unique).
  - exact(types phi).
  - exact(infer_current phi).
  - exact(sort_current phi).
  - exact(defeq phi).
Qed.
Lemma sized:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros phi values hv m hm d hd;eapply SourcePrefixConditions.sized with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(prop:=prop)(large:=large)(g:=g)(pre:=pre);
    try eassumption.
  - exact(FormerCheckFacts.name_nodup_true _ names_unique).
  - exact(types phi).
  - exact(infer_current phi).
  - exact(sort_current phi).
  - exact(normal phi).
  - exact(defeq phi).
Qed.
Lemma index_props:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Proof.
  intros phi values hv m hm hz;eapply AcceptedIndexBounds.propositions with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g)(pre:=pre);try eassumption.
  - exact(FormerCheckFacts.name_nodup_true _ names_unique).
  - exact(defeq phi).
  - exact(types phi).
Qed.
Theorem installed:exists sss:list(list(list RecursiveMinor.Slot)),
  (forall m j d,m<k->nth_error(data m)j=Some d->forall c cs cv nf recorded x,
    nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->
    ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
    classCtorOf ops env2 p(map cv_type cvs)rd ms c(cv,nf)=ret x->
    Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(nth j(nth m sss[])[])) /\
  SourceLargeRecursorBatch.Result C M H env1 env2 model1 model2 p ctx g pre isorts ids dss base ctors
    (fun m j=>nth j(nth m sss[])[])env2 model2 0 out.
Proof.
  destruct(SourceFiniteSlots.family env1 env2 ops ctx holes p cvs ids ctors outs dss g rd initial ms
    context_run alignment classes_run normals_run classctors_run unique names_unique normal_frame arity framed)as[sss hslots].
  exists sss;split;[exact hslots|];exact(SourceLargeRecursorBatch.installed C M H env0 env1 env2 model0 model1 model2 ops rawp p isRec cvs ctx holes g pre isorts ids dss base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
    sort_declared indices_declared metadata assignments ctors outs sortss rd initial ms prop large
    (fun m j=>nth j(nth m sss[])[])gen_classes gen_slots classes_run normals_run classctors_run alignment unique
    (FormerCheckFacts.name_nodup_true _ names_unique)ctor_runs levels ctor_support ctor_declared ctor_values
    defeq_current types_current normal framed arity annotated index_props hslots formerTys gen_types former_types index_fields sized
    OccChoice TupleExt TreeMeta(combine(InductiveBlocks.bs_members p)cvs)checkedSorts nested guardBlock guardOut groups_run members_shape gen_run gen_level large_flag infer_current sort_current prefix_eq prefix_scope infer_calls sort_calls block gens out pins types_run rules_run flat_targets).
Qed.
End Minor.
End SourceCheckedRecursorWitness.
Print Assumptions SourceCheckedRecursorWitness.installed.
