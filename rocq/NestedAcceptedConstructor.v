(** Full nested constructor typing from the executed former/constructor
    checks, actual positivity data and fitted common parameters. Every
    operator law and annotated crest reading is constructed here; only
    source checker services and preceding stored families remain inputs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping CoreKnot FormerCheckFacts AcceptedBlockMetadata AcceptedBlockFrames
  EnvironmentGrowth SourceClaims SourceServices SourcePropExecution SourceKnot SourceSignedContext NestedPosDeriv NestedRootContext
  SourceVariableBindings SourceOpenBindings ParameterContextBridge HoleMono HoleAcc HoleFrame FlatTeleAcc
  NestedRootData NestedConstructorChecks NestedAcceptedContexts NestedAbsoluteData NestedConstructorOutputs
  SourceSignedNestedBlock SourceNestedBlockAccessibility IndexedCtor IndexedCtorAccess InductiveValues
  NestedConstructorTyping NestedConstructorReturn SourceFramedReading
  FormerReplacementReading CtorCheckFacts FlatConstructorInstall BlockHoleFacts SourceNestedRetainedBounds
  SourceVariableBindings SourceContext NestedMonoMotive NestedPosShape SourceNestedReading TupleTower FieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAcceptedConstructor.
Import BlockInstallation BlockPositivity CoreKnot SourceVariableBindings.
Section Operator.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(mode:CheckMode)(fuel:nat)
  (np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum))(base:nat->V)(values:list V)(u:nat->nat).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation params:=(HoleMonotonicity.consList values base).
Local Abbreviation w:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval1 env1 phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval1 env1 phi k u ids params).
Local Abbreviation fields:=(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[])).
Local Abbreviation results:=(SourceNestedBlockAccessibility.results ctx(fun m=>nth m data[])).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv)/\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis common_fit:forall m cv,nth_error cvs m=Some cv->HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values.
Hypothesis foundation:SourceSignedContext.Holds C M H env1 cval1 ctx.
Hypothesis calls:forall f,SourceKnot.Sound env1 model1 phi(pureKnot mode f).
Definition infer:=SourceKnot.infer_sound env1 model1 phi(pureKnot mode fuel)(calls fuel).
Lemma sort:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Proof. intros d ty s run;apply SourcePropExecution.ensure_sort in run;exact(SourceKnot.whnf_sound env1 model1 phi(pureKnot mode fuel)(calls fuel)d ty(ESort s)run). Qed.
Lemma checked:forall m,m<k->forall d,In d(nth m data[])->NestedRootData.Checked ops env1 ctx holes d.
Proof.
  intros m bound d inside;exact(proj2(proj2(NestedConstructorChecks.datum ops env0 env1 np decl rawp p isRec cvs ctx holes ids ctors sorts data
    shape_run accepted context_run index_fields groups_run alignment m d inside))).
Qed.
Lemma absolute:forall m,m<k->forall d,In d(nth m data[])->NestedAbsoluteData.Checked ops env1 ctx d.
Proof.
  pose proof(NestedAbsoluteData.groups ops env1 ctx holes ctors data alignment abs_run)as all.
  intros m bound d inside;destruct(nth_error data m)as[row|]eqn:atrow.
  - rewrite(nth_error_nth _ _ [] atrow)in inside.
    exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)all row(nth_error_In _ _ atrow))d inside).
  - apply nth_error_None in atrow;rewrite nth_overflow in inside by exact atrow;contradiction.
Qed.
Lemma root:NestedPositivity.RootOk ctx.
Proof. exact(NestedRootContext.checked ops env0 rawp isRec env1 cvs p ctx holes accepted context_run unique). Qed.
Lemma arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof. exact(AcceptedBlockMetadata.arity ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique ids index_fields). Qed.
Lemma known:forall m,m<k->forall d,In d(nth m data[])->Known(ctxParams ctx++holes)(NestedRootData.crest d).
Proof.
  intros m bound d inside;eapply NestedAcceptedContexts.known;try eassumption.
Qed.
Lemma annotated:forall m,m<k->forall d,In d(nth m data[])->
  ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros m bound d inside;eapply NestedAcceptedContexts.framed;try eassumption;[exact infer|exact sort].
Qed.
Theorem fit_accessible:exists A,HoleAccessibility.SmallAt C M w A/\
  IndexedConstructorAccess.FitAcc C M H cval1 env1 phi w k u indices frame fields results A.
Proof.
  eapply SourceSignedNestedBlock.fit_accessible with(env:=env1)(model:=model1)(mode:=mode)(fuel:=fuel)
    (holes:=holes)(vars:=ctxParams ctx++holes);try eassumption.
  - exact root.
  - exact arity.
  - exact(AcceptedBlockFrames.depth env1 p cvs ctx holes context_run).
  - exact(AcceptedBlockFrames.bindings ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique).
  - eapply NestedAcceptedContexts.satisfied;try eassumption.
  - exact checked.
  - exact known.
  - exact annotated.
  - exact absolute.
Qed.
Theorem operator_closed:exists l,Tuples.IsClosedTuple C M w k indices
  (IndexedConstructors.operator C M H cval1 env1 phi w u indices frame fields results)l.
Proof.
  eapply SourceSignedNestedBlock.operator_closed with(env:=env1)(model:=model1)(mode:=mode)(fuel:=fuel)
    (holes:=holes)(vars:=ctxParams ctx++holes);try eassumption.
  - exact root.
  - exact arity.
  - exact(AcceptedBlockFrames.depth env1 p cvs ctx holes context_run).
  - exact(AcceptedBlockFrames.bindings ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique).
  - eapply NestedAcceptedContexts.satisfied;try eassumption.
  - exact checked.
  - exact known.
  - exact annotated.
  - exact absolute.
Qed.
Definition carrier:=IndexedConstructors.carrier C M H cval1 env1 phi w k u indices frame fields results.
Definition constructor:=InductiveValues.constructorValue C M H cval1 env1 phi w k u indices frame fields results.
Theorem satisfied:NestedMonoMotive.Satisfied env1 model1 phi(ctxParams ctx++holes)
  (MemberHoleFrames.accRel C M H cval1 env1 phi w k u ids params).
Proof. eapply NestedAcceptedContexts.satisfied;try eassumption. Qed.
Theorem domains:forall m,m<k->forall d,In d(nth m data[])->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi w
    (MemberHoleFrames.accRel C M H cval1 env1 phi w k u ids params)
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
Proof.
  eapply SourceSignedNestedBlock.domains with(holes:=holes)(vars:=ctxParams ctx++holes).
  - exact satisfied.
  - exact checked.
  - exact annotated.
  - exact absolute.
  - exact calls.
Qed.
Lemma maps:Tuples.MapsTuple C M w k indices
  (IndexedConstructors.operator C M H cval1 env1 phi w u indices frame fields results).
Proof.
  apply(IndexedConstructors.operator_maps C M H).
  intros X candidate m bound fs selected positive;unfold SourceNestedBlockAccessibility.fields in selected.
  apply in_map_iff in selected as[d[<- inside]].
  exact(domains m bound d inside(frame X)(frame X)
    (MemberHoleFrames.accRel_refl C M H cval1 env1 phi w k u ids params X candidate)positive).
Qed.
Lemma monotone:Tuples.MonoTuple C M w k indices
  (IndexedConstructors.operator C M H cval1 env1 phi w u indices frame fields results).
Proof.
  destruct fit_accessible as[A[small fit]].
  exact(IndexedConstructorAccess.fitAcc_mono C M H cval1 env1 phi w k u indices frame fields results A fit).
Qed.
Lemma at_crest:forall m,m<k->forall d,In d(nth m data[])->
  SourceFramedReading.At env1 model1 phi(frame carrier)(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros m bound d inside;exists(ContextOf(ctxParams ctx++holes));split;[exact(annotated m bound d inside)|].
  exact(proj1(satisfied(frame carrier)(frame carrier)
    (MemberHoleFrames.accRel_refl C M H cval1 env1 phi w k u ids params carrier(Tuples.lfpTuple_mem C M H _ _ _ _)))).
Qed.
Theorem crest:forall m j d ty,m<k->nth_error(nth m data[])j=Some d->
  getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(NestedRootData.result d))=length(ids m)->
  P.mem C(constructor m j)(interp cval1 env1 phi(frame carrier)(OpenTyping.readAt(hiAt ctx 0)(NestedRootData.crest d))).
Proof.
  exact(NestedConstructorTyping.crest C M H env1 model1 phi ops ctx w u ids params(fun m=>nth m data[])holes
    (SourceKnot.whnf_sound env1 model1 phi(pureKnot mode fuel)(calls fuel))checked at_crest operator_closed monotone maps).
Qed.
Theorem accepted_crest:forall cv nf cvTa c m j sort prop large cv' fieldSorts d,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->nth_error(nth m data[])j=Some d->
  checkSumCtor ops env1 env1 c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa=ret(cv',fieldSorts)->
  NestedRootData.Matches ops env1 ctx holes(cv,nf)d->
  P.mem C(constructor m j)(interp cval1 env1 phi(frame carrier)(OpenTyping.readAt(hiAt ctx 0)(NestedRootData.crest d))).
Proof.
  intros cv nf cvTa c m j sort prop large cv' fieldSorts d levels member found check matching.
  destruct(NestedConstructorReturn.block p cvs(Env_find env1)ctx holes context_run ops env1 env1 cv nf cvTa c m(length(ids m))
    sort prop large cv' fieldSorts d levels member check matching)as[ty[head count]].
  apply InductiveBlocks.findNameIdx_sound in member.
  apply(crest m j d ty);try assumption;apply nth_error_Some;rewrite member;discriminate.
Qed.
Theorem accepted_declared:forall cv nf cvTa c m j sort prop large cv' fieldSorts d pds body,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->nth_error(nth m data[])j=Some d->
  checkSumCtor ops env1 env1 c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa=ret(cv',fieldSorts)->
  NestedRootData.Matches ops env1 ctx holes(cv,nf)d->
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body)->
  FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frame carrier)->
  P.mem C(constructor m j)(interp cval1 env1 phi
    (HoleMonotonicity.consList(map(fun a=>interp cval1 env1 phi(frame carrier)(OpenTyping.readAt(hiAt ctx 0)a))(ctxParams ctx))(frame carrier))body).
Proof.
  intros cv nf cvTa c m j sort prop large cv' fieldSorts d pds body levels member found check matching strip applications.
  destruct(NestedConstructorReturn.block p cvs(Env_find env1)ctx holes context_run ops env1 env1 cv nf cvTa c m(length(ids m))
    sort prop large cv' fieldSorts d levels member check matching)as[ty[head count]].
  apply InductiveBlocks.findNameIdx_sound in member.
  assert(bound:m<k)by(apply nth_error_Some;rewrite member;discriminate).
  destruct(BlockHoleFacts.blockNestCtx_shapes p cvs(Env_find env1)ctx holes context_run)as[names[lps[npcount[params_count holes_run]]]].
  destruct(ConstructorCheckFacts.checkSumCtor_return ops env1 env1 c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa cv' fieldSorts check)
    as[env_same[header more]].
  destruct(FlatConstructorInstallation.checkConstantVal_scope ops env1 cv header)as[free closed].
  destruct matching as[source[arity[unique_source[crest_run rest]]]];cbn[fst snd]in source.
  rewrite source,levels,BlockHoleFacts.instantiateLevels_identity in crest_run.
  eapply(NestedConstructorTyping.declared_body C M H env1 model1 phi ops ctx w u ids params(fun m=>nth m data[])holes
    (SourceKnot.whnf_sound env1 model1 phi(pureKnot mode fuel)(calls fuel))checked at_crest operator_closed monotone maps
    m j d ty bound found head count(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)pds body).
  - symmetry;exact(proj1(BlockHoleFacts.nestHoles_vars ctx holes holes_run)).
  - exact applications.
  - exact(BlockHoleFacts.blockNestCtx_images_closed p cvs(Env_find env1)ctx holes context_run).
  - exact free.
  - exact closed.
  - rewrite params_count;exact strip.
  - exact crest_run.
Qed.
End Operator.
End NestedAcceptedConstructor.
Print Assumptions NestedAcceptedConstructor.accepted_crest.
Print Assumptions NestedAcceptedConstructor.accepted_declared.
