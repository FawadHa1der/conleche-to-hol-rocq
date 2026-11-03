(** Compose actual checked constructor groups in source consBlockCtors order.
    Every group uses the original former model; this module constructs all
    intervening EnvModels and preserves exact stored values across groups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame
  FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorCheckFacts FlatConstructorInstall
  CurriedConstructorInstall CurriedValueTransfer FormerReplacementReading FormerCheckFacts ConstructorGroupFacts
  EnvironmentGrowth GrowingReading ConstructorGroupInstall.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorBatchInstallation.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Lemma fresh_prefix:forall env cs rest,ConstructorGroupInstallation.FreshList env(cs++rest)->ConstructorGroupInstallation.FreshList env cs.
Proof.
  intros env cs rest[hn hf];split.
  - rewrite map_app in hn;exact(NoDup_app_remove_r _ _ hn).
  - intros cv nf hc;apply(hf cv nf);apply in_or_app;left;exact hc.
Qed.
Lemma fresh_after:forall np cs env rest,ConstructorGroupInstallation.FreshList env(cs++rest)->
  ConstructorGroupInstallation.FreshList(InductiveBlocks.consSumCtors np cs env)rest.
Proof.
  intros np cs;induction cs as[|[cv nf]cs ih];intros env rest hf;[exact hf|].
  apply ih;exact(ConstructorGroupInstallation.fresh_tail env cv nf(cs++rest)np hf).
Qed.
Section Batch.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(find:Name->option ConstantInfo)(holes:list Expr)
  (env0:Env)(cvTa:nat->ConstantVal)(prop large:bool)
  (css:list(list(ConstantVal*nat)))(sorts:nat->list(list Level))(outs:nat->list(list NestFieldKind*Expr)).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation pds cv:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Hypothesis member:forall m,m<length css->InductiveBlocks.findNameIdx(ctxNames ctx)(nth m(ctxNames ctx)NAnon)=Some m.
Hypothesis accepted:forall m cs,nth_error css m=Some cs->checkSumCtors ops env0 env(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large(cvTa m)cs=ret(cs,sorts m).
Hypothesis matches:forall m cs,nth_error css m=Some cs->ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes)cs(outs m)(data m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat css)->cv_lparams cv=ctxLps ctx.
Hypothesis unique:Name_nodup(map(fun a=>cv_name(fst a))(concat css))=true.
Hypothesis closed_type_sound:forall cv,checkConstantVal ops env cv=ret tt->forall phi rho,
  WellDenoted cval env phi rho(cv_type cv) /\ IsTy(interp cval env phi rho(cv_type cv)).
Hypothesis whnf_reading:forall phi,WhnfTypeReading cval env phi ops.
Hypothesis checked:forall q,q<k->forall z,In z(data q)->FlatBlockAccessibility.DatumChecked ops env ctx z.
Hypothesis scoped:forall q,q<k->forall z,In z(data q)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis former_arity:forall q name,nth_error(ctxNames ctx)q=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids q).
Hypothesis graded:forall cv nf,In(cv,nf)(concat css)->forall phi xs,HoleMonotonicity.SpineFit cval env phi base(pds cv)xs->forall q,q<k->forall z,In z(data q)->
  GradedOn cval env phi(MemberHoleFrames.accRel C M H cval env phi(w phi)k(u phi)ids(HoleMonotonicity.consList xs base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis sized:forall cv nf,In(cv,nf)(concat css)->forall phi xs,HoleMonotonicity.SpineFit cval env phi base(pds cv)xs->forall q,q<k->forall z,In z(data q)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi(w phi)(MemberHoleFrames.accRel C M H cval env phi(w phi)k(u phi)ids(HoleMonotonicity.consList xs base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs z)).
Hypothesis former_apps:forall cv nf,In(cv,nf)(concat css)->forall phi xs,HoleMonotonicity.SpineFit cval env phi base(pds cv)xs->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Definition value m j cv phi:=CurriedConstructorInstallation.curried C M H cval env phi ctx(w phi)(u phi)ids data base(pds cv)m j.
Lemma group_in:forall m cs,nth_error css m=Some cs->forall a,In a cs->In a(concat css).
Proof. intros m cs hc a ha;apply in_concat;exists cs;split;[eapply nth_error_In;exact hc|exact ha]. Qed.
Definition install_group m cs(hc:nth_error css m=Some cs)env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows env cval env'(em_cval model'))(fresh:ConstructorGroupInstallation.FreshList env' cs):
  ConstructorGroupInstallation.GroupResult C M H env model ctx isorts ids data m env' model' 0 cs.
Proof.
  assert(hm:m<length css)by(apply nth_error_Some;rewrite hc;discriminate).
  refine(ConstructorGroupInstallation.install_tail C M H env model ops ctx isorts ids data p cvs find holes env0(cvTa m)
    (nth m(ctxNames ctx)NAnon)m prop large cs(sorts m)(outs m)context_run(member m hm)(accepted m cs hc)(matches m cs hc)
    _ closed_type_sound whnf_reading checked scoped former_arity _ _ _ OccChoice TupleExt TreeMeta cs 0 env' model' growth fresh _).
  - intros cv nf hi;apply(levels cv nf);exact(group_in m cs hc(cv,nf)hi).
  - intros cv nf hi;exact(graded cv nf(group_in m cs hc(cv,nf)hi)).
  - intros cv nf hi;exact(sized cv nf(group_in m cs hc(cv,nf)hi)).
  - intros cv nf hi;exact(former_apps cv nf(group_in m cs hc(cv,nf)hi)).
  - intros;assumption.
Defined.
Definition BatchResult env'(model':EnvModel env')m rest:=
  {out:EnvModel(InductiveBlocks.consBlockCtors(ctxNumParams ctx)rest env') &
    EnvironmentGrowth.Grows env'(em_cval model')(InductiveBlocks.consBlockCtors(ctxNumParams ctx)rest env')(em_cval out) /\
    forall l cs,nth_error rest l=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
      Env_find(InductiveBlocks.consBlockCtors(ctxNumParams ctx)rest env')(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\
      forall phi,em_cval out(cv_name cv)phi=value(m+l)j cv phi}.
Definition install_tail:forall rest m env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env cval env'(em_cval model')->ConstructorGroupInstallation.FreshList env'(concat rest)->
  (forall l cs,nth_error rest l=Some cs->nth_error css(m+l)=Some cs)->BatchResult env' model' m rest.
Proof.
  induction rest as[|cs rest ih];intros m env' model' hg hf hp.
  - exists model';split;[constructor|intros[|l]cs hl;discriminate].
  - assert(hm:nth_error css m=Some cs)by(replace m with(m+0)by lia;apply(hp 0 cs);reflexivity).
    destruct(install_group m cs hm env' model' hg(fresh_prefix env' cs(concat rest)hf))as[next[hg1 hs1]].
    assert(hrest:forall l c,nth_error rest l=Some c->nth_error css(S m+l)=Some c).
    { intros l c hl;replace(S m+l)with(m+S l)by lia;apply(hp(S l)c);exact hl. }
    destruct(ih(S m)_ next(EnvironmentGrowth.grows_trans hg hg1)(fresh_after(ctxNumParams ctx)cs env'(concat rest)hf)hrest)as[out[hg2 hs2]].
    exists out;split;[exact(EnvironmentGrowth.grows_trans hg1 hg2)|].
    intros[|l]cs' hcs j cv nf hc.
    + cbn[nth_error]in hcs;inversion hcs;subst cs';replace(m+0)with m by lia.
      destruct(hs1 j cv nf hc)as[hfind hvalue].
      destruct(EnvironmentGrowth.grows_find_value hg2(cv_name cv)hfind)as[hn he];split;[exact hn|].
      intro phi;change(em_cval out(cv_name cv)phi=value m j cv phi);rewrite(he phi);exact(hvalue phi).
    + replace(m+S l)with(S m+l)by lia;exact(hs2 l cs' hcs j cv nf hc).
Defined.
Lemma freshness:ConstructorGroupInstallation.FreshList env(concat css).
Proof.
  split;[apply FormerCheckFacts.name_nodup_true;exact unique|].
  intros cv nf hin;apply in_concat in hin as[cs[hcs hc]];apply In_nth_error in hcs as[m hm];apply In_nth_error in hc as[j hj].
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ (accepted m cs hm))j cv nf hj)as[us[hu hr]].
  pose proof(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)))as ht.
  exact(proj1(checkConstantVal_inv ops env cv ht)).
Qed.
Definition installed:BatchResult env model 0 css.
Proof. apply(install_tail css 0 env model);[constructor|exact freshness|intros;assumption]. Defined.
End Batch.
End ConstructorBatchInstallation.
Print Assumptions ConstructorBatchInstallation.installed.
