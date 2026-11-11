(** Named installation of every constructor in a full nested accepted
    block. Actual comparison, positivity, absolute-sort and support runs
    derive each curried value's declared type. The finite installer then
    preserves all previous names and assigns these exact values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity CoreKnot FormerCheckFacts FormerLookupFacts AcceptedMotiveRange AcceptedIndexBounds
  AcceptedBlockMetadata ConstructorBatchFacts ConstructorGroupFacts CtorCheckFacts HoleMono HoleAcc FlatBlockAccess
  EnvironmentGrowth SourceKnot SourceServices SourceClaims SourceSignedContext SourceInstalledResolution
  SourceTablePresence SourceResolveNative CachedBlockStatic NestedRootData NestedSemanticData NestedConstructorOutputs
  NestedDataRows NestedCurriedConstructor NestedConstructorBindings CurriedFormerInstall CurriedConstructorInstall
  CurriedValueTransfer TypedConstructorBatch ConstructorStageConditions FormerReplacementReading NestedValueRepresentation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorBatch.
Import BlockInstallation BlockPositivity CoreKnot.
Section Batch.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(mode:CheckMode)(fuel:nat)
  (np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))
  (sorts:list(list(list Level)))(data:list(list NestedRootData.Datum)).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis shape_run:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis ctor_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis uniform:nestUniform ctx ctors=ret tt.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis raw:SourceInstalledResolution.Holds env0.
Hypothesis presence:SourceTablePresence.Holds env0.
Hypothesis native:SourceResolveNative.Installed env0.
Hypothesis static:CachedBlockStatic.Holds env0.
Hypothesis foundation:SourceSignedContext.Holds C M H env1 cval1 ctx.
Hypothesis calls0:forall phi,SourceKnot.Sound env0 model0 phi(pureKnot mode fuel).
Hypothesis calls1:forall phi f,SourceKnot.Sound env1 model1 phi(pureKnot mode f).
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  cval1 name phi=CurriedFormerInstallation.curried C M H cval0 env0 phi ctx(w phi)(u phi)ids(NestedSemanticData.table data)base(pds m)m.
Definition types0 phi cv checked rho:=SourceServices.checked_type env0 model0(pureKnot mode fuel)calls0 cv checked phi rho.
Definition types1 phi cv checked rho:=SourceServices.checked_type env1 model1(pureKnot mode fuel)(fun psi=>calls1 psi fuel)cv checked phi rho.
Definition defeq0:=SourceServices.defeq env0 model0(pureKnot mode fuel)calls0.
Definition defeq1:=SourceServices.defeq env1 model1(pureKnot mode fuel)(fun phi=>calls1 phi fuel).
Definition infer1:=SourceServices.infer env1 model1(pureKnot mode fuel)(fun phi=>calls1 phi fuel).
Definition sort1:=SourceServices.sort env1 model1(pureKnot mode fuel)(fun phi=>calls1 phi fuel).
Definition normal1 phi:=SourceKnot.whnf_sound env1 model1 phi(pureKnot mode fuel)(calls1 phi fuel).
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run). Qed.
Lemma levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Proof. exact(AcceptedBlockMetadata.constructor_levels _ _ _ _ _ _ _ _ _ _ _ shape_run accepted context_run _ _ groups_run). Qed.
Lemma runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)(nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,nth m sorts[]).
Proof. eapply AcceptedBlockMetadata.constructor_runs;try eassumption. Qed.
Lemma constant_checked:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->checkConstantVal ops env1 cv=ret tt.
Proof.
  intros m cs row j cv nf ctor;destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(runs m cs row))j cv nf ctor)
    as[us[sorts_entry run]].
  exact(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run))).
Qed.
Lemma member_bound:forall m cs,nth_error ctors m=Some cs->m<k.
Proof.
  intros m cs row;pose proof(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run))as count.
  assert(bound:m<length ctors)by(apply nth_error_Some;rewrite row;discriminate).
  rewrite count,length_map,length_combine in bound;rewrite <-names,length_map;lia.
Qed.
Definition value m j cv phi:=CurriedConstructorInstallation.curried C M H cval1 env1 phi ctx(w phi)(u phi)ids
  (NestedSemanticData.table data)base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Lemma value_congr:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  forall phi psi,(forall name,phi name=psi name)->value m j cv phi=value m j cv psi.
Proof.
  intros m cs row j cv nf ctor phi psi equal.
  apply(CurriedValueTransfer.constructor_phi_congr C M H cval1 env1 ctx(ctxSort ctx)isorts ids(NestedSemanticData.table data)base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)(em_cval_congr model1)phi psi equal m j(member_bound m cs row)).
  destruct(NestedDataRows.forward _ _ _ _ _ alignment m cs row)as[ds[atrow relation]].
  destruct(NestedDataRows.forward _ _ _ _ _ relation j(cv,nf)ctor)as[d[atctor matching]].
  unfold FlatBlockAccessibility.fields,NestedSemanticData.table;rewrite !length_map,(nth_error_nth _ _ []atrow).
  apply nth_error_Some;rewrite atctor;discriminate.
Qed.
Lemma parameters:forall phi cv nf,In(cv,nf)(concat ctors)->forall xs,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)xs->
  forall m cvm,nth_error cvs m=Some cvm->HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cvm)xs.
Proof.
  intros phi cv nf inside xs fit m cvm found.
  eapply ConstructorStageConditions.parameters with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(holes:=holes)(ids:=ids)(ctors:=ctors)(sortss:=fun m=>nth m sorts[])(prop:=InductiveBlocks.bs_isProp p)
    (large:=InductiveBlocks.bs_large p)(checkedSorts:=sorts)(ctor:=cv)(nf:=nf);try eassumption.
  all:first[exact(defeq0 phi)|exact(types0 phi)|exact(defeq1 phi)|exact(types1 phi)|exact runs].
Qed.
Lemma applications:forall cv nf,In(cv,nf)(concat ctors)->forall phi xs,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)xs->
  FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (NestedValueRepresentation.frame C M H cval1 env1 phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base)).
Proof.
  eapply NestedConstructorBindings.nested_apps with(env0:=env0)(model0:=model0)(mode:=mode)(fuel:=fuel)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(indexRows:=indexRows)(ctors:=ctors)(checkedSorts:=sorts)(sourceNp:=np)(sourceDecl:=decl);try eassumption.
  all:first[exact defeq0|exact types0|exact defeq1|exact types1|exact infer1|exact sort1|exact normal1].
Qed.
Lemma value_mem:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  forall phi rho,P.mem C(value m j cv phi)(interp cval1 env1 phi rho(cv_type cv)).
Proof.
  intros m cs row j cv nf ctor phi rho.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(runs m cs row))j cv nf ctor)as[us[sort_entry run]].
  destruct(NestedDataRows.forward _ _ _ _ _ alignment m cs row)as[ds[atrow relation]].
  destruct(NestedDataRows.forward _ _ _ _ _ relation j(cv,nf)ctor)as[d[atctor matching]].
  assert(inside:In(cv,nf)(concat ctors))by(apply in_concat;exists cs;split;[eapply nth_error_In;exact row|eapply nth_error_In;exact ctor]).
  assert(found:nth_error(nth m data[])j=Some d)by(rewrite(nth_error_nth _ _ []atrow);exact atctor).
  assert(member:InductiveBlocks.findNameIdx(ctxNames ctx)(nth m(ctxNames ctx)NAnon)=Some m).
  { apply ConstructorBatchFacts.findNameIdx_nth;[exact unique|exact(member_bound m cs row)]. }
  pose proof(constant_checked m cs row j cv nf ctor)as header.
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run)as strip.
  assert(typed:P.mem C(value m j cv phi)(interp cval1 env1 phi base(cv_type cv))).
  { eapply NestedCurriedConstructor.typed with(env0:=env0)(model0:=model0)(mode:=mode)(fuel:=fuel)(np:=np)(decl:=decl)
      (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(ctors:=ctors)(sorts:=sorts)(holes:=holes)(d:=d)(nf:=nf)
      (cvTa:=nth m cvs InductiveBlocks.defaultCV)(c:=nth m(ctxNames ctx)NAnon)(sort:=ctxSort ctx)
      (prop:=InductiveBlocks.bs_isProp p)(large:=InductiveBlocks.bs_large p)(cv':=cv)(fieldSorts:=us)
      (body:=ConstructorGroupFacts.parameterBody(ctxNumParams ctx)cv);try eassumption.
    all:first[exact(types0 phi)|exact(calls1 phi)|exact(levels cv nf inside)|exact(proj1(types1 phi cv header base))|
      exact(parameters phi cv nf inside)|exact(applications cv nf inside phi)]. }
  destruct(checkConstantVal_inv ops env1 cv header)as[fresh[reserved[closed[bounded rest]]]].
  rewrite(interp_closed cval1 env1 phi(cv_type cv)base rho bounded)in typed;exact typed.
Qed.
Definition installed:
  {out:EnvModel(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)&
    EnvironmentGrowth.Grows env1 cval1(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)(em_cval out)/\
    forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1)(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf)/\
      forall phi,em_cval out(cv_name cv)phi=value m j cv phi}.
Proof.
  exact(TypedConstructorBatch.installed C M H env1 model1 ops(ctxNumParams ctx)ctors value ctor_unique
    (fun cv checked phi rho=>types1 phi cv checked rho)constant_checked value_congr value_mem).
Defined.
End Batch.
End NestedConstructorBatch.
Print Assumptions NestedConstructorBatch.installed.
