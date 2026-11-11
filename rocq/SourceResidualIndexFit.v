(** The typed, inhabited residual of an actual constructor certificate
    recovers its fitted parameter and index vectors in the frozen family
    model. This also applies when the constructor value itself is a proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping HoleMono HoleFrame FlatBlockAccess CurriedFormerInstall TupleTower SpineModel
  SourceConstructorResidual SourceIndexedFormer SourceSpines SourceProjectionTypes IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResidualIndexFit.
Import BlockInstallation BlockPositivity OpenTyping.
Section Fit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(pds:list Expr)(m:nat).
Variables(next:Env)(nextval:Name->(Name->nat)->V)(theta:Name->nat)(dep:nat)(rho:nat->V).
Local Abbreviation vals:=(fun es=>map(fun a=>interp nextval next theta rho(readAt dep a))es).
Theorem certified:forall ops env0 name lps ni sort prop large ctor nf former out sorts,
  checkSumCtor ops env0 env name lps(ctxNumParams ctx)ni sort prop large ctor nf former=ret(out,sorts)->
  cv_lparams ctor=lps->length pds=ctxNumParams ctx->length(ids m)=ni->
  forall us args residual,length us=length lps->length args=ctxNumParams ctx+nf->
  Forall(fun a=>bvarBound a=0)args->
  IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)us(cv_type ctor))args=Some residual->
  SourceProjectionTypes.head nextval next theta name us=
    CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m->
  IsTy(interp nextval next theta rho(readAt dep residual))->
  forall x,x ∈ˢ interp nextval next theta rho(readAt dep residual)->
  HoleMonotonicity.SpineFit cval env phi base pds(firstn(ctxNumParams ctx)(vals args)) /\
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)(vals args))base)
    (ids m)(vals(skipn(ctxNumParams ctx)(getAppArgs residual))) /\
  x ∈ˢ P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)(vals args))base)m)
    (TupleTowers.tupW C M(u m)(vals(skipn(ctxNumParams ctx)(getAppArgs residual)))).
Proof.
  intros ops env0 name lps ni sort prop large ctor nf former out sorts hctor hl hp hi us args residual hu ha hb hr hhead ht x hx.
  destruct(SourceConstructorResidual.result ops env0 env name lps(ctxNumParams ctx)ni sort prop large ctor nf former out sorts
    hctor hl us args residual hu ha hb hr)as[hh[hn[hparams hindices]]].
  assert(hread:interp nextval next theta rho(readAt dep residual)=
    SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)
      (firstn(ctxNumParams ctx)(vals args)++vals(skipn(ctxNumParams ctx)(getAppArgs residual)))).
  { rewrite <-(mkAppN_getApp residual)at 1;rewrite SourceSpines.reading,hh,SpineModel.interp_apps.
    change(readAt dep(EConst name us))with(EConst name us).
    rewrite SourceProjectionTypes.head_rho,hhead,map_map.
    f_equal;change(vals(getAppArgs residual)=firstn(ctxNumParams ctx)(vals args)++vals(skipn(ctxNumParams ctx)(getAppArgs residual))).
    rewrite firstn_map,<-hparams,<-map_app,firstn_skipn;reflexivity. }
  exact(SourceIndexedFormer.saturated C M H cval env phi ctx w u ids data base pds m
    (firstn(ctxNumParams ctx)(vals args))(vals(skipn(ctxNumParams ctx)(getAppArgs residual)))
    ltac:(rewrite length_firstn,length_map,ha,hp,Nat.min_l;[reflexivity|lia])
    ltac:(rewrite length_map,hindices,hi;reflexivity)
    (eq_rect _ IsTy ht _ hread)x(eq_rect _ (fun T=>x ∈ˢ T)hx _ hread)).
Qed.
End Fit.
End SourceResidualIndexFit.
Print Assumptions SourceResidualIndexFit.certified.
