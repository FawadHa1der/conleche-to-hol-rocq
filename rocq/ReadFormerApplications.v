(** The precise interpreted-name support version of the stored member assignment bridge.
    Stored member assignments supply the exact former-application reading
    used by constructor replacement. Member parameter telescopes may differ;
    the source parameter comparison must prove fit in each one. Identity
    universe instantiation is justified by declared syntax, not by assuming
    equality of entire valuation functions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping BlockHoleFacts BlockParameterValues
  HoleMono HoleFrame FlatBlockAccess CurriedFormerInstall CurriedConstructorInstall
  FormerReplacementReading ReadNameSupport DeclaredValueLevels EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module ReadFormerApplications.
Import BlockInstallation BlockPositivity OpenTyping.
Section Applications.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V)(pds:nat->list Expr).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Hypothesis growth:EnvironmentGrowth.Grows env cval env' cval'.
Hypothesis resolved:forall m,m<k->ReadNameSupport.Support env ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m c,nth_error(ctxNames ctx)m=Some c->exists ci,
  Env_find env' c=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m c,nth_error(ctxNames ctx)m=Some c->forall phi,
  cval' c phi=CurriedFormerInstallation.curried C M H cval env phi ctx(w phi)(u phi)ids data base(pds m)m.
Theorem constant_read:forall phi m c,nth_error(ctxNames ctx)m=Some c->forall rho,
  interp cval' env' phi rho(EConst c(map LParam(ctxLps ctx)))=
  CurriedFormerInstallation.curried C M H cval' env' phi ctx(w phi)(u phi)ids data base(pds m)m.
Proof.
  intros phi m c hc rho;assert(hm:m<k)by(apply nth_error_Some;rewrite hc;discriminate).
  destruct(metadata m c hc)as[ci[hci hl]];cbn[interp];rewrite hci,hl,(assignments m c hc).
  rewrite(DeclaredValueLevels.former_identity C M H cval env(ctxLps ctx)congr ctx(ctxSort ctx)isorts ids data base(pds m)
    sort_declared indices_declared(declared m hm)phi m hm).
  exact(ReadNameSupport.former C M H cval cval' env env'
    (GrowingReading.lookup env cval env' cval' growth)(GrowingReading.values env cval env' cval' growth)
    ctx(w phi)(u phi)ids data base(pds m)(resolved m hm)phi m hm).
Qed.
Theorem applications:forall p cvs find holes,blockNestCtx p cvs find=ret(ctx,holes)->
  forall phi xs,length xs=ctxNumParams ctx->
  (forall m,m<k->HoleMonotonicity.SpineFit cval' env' phi base(pds m)xs)->
  FormerReplacementReading.FormerApplications cval' env' phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval' env' phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base)).
Proof.
  intros p cvs find holes hb phi xs hlen hfit m c h hc hh.
  assert(hm:m<k)by(apply nth_error_Some;rewrite hc;discriminate).
  rewrite(constant_read phi m c hc).
  pose proof(BlockParameterValues.actual_params C M H cval' env' phi p cvs find ctx holes hb(u phi)ids base xs
    (CurriedConstructorInstallation.carrierAt C M H cval' env' phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base))hlen)as hp.
  change(map(fun a=>interp cval' env' phi
    (CurriedConstructorInstallation.frameAt C M H cval' env' phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base))
    (readAt(hiAt ctx 0)a))(ctxParams ctx)=xs)in hp.
  rewrite hp;transitivity(CurriedFormerInstallation.formerAt C M H cval' env' phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base)m).
  - exact(CurriedFormerInstallation.curried_app C M H cval' env' phi ctx(w phi)(u phi)ids data base(pds m)m xs(hfit m hm)).
  -
  destruct(BlockHoleFacts.blockNestCtx_shapes p cvs find ctx holes hb)as[h1[h2[h3[hparams hholes]]]].
  destruct(proj2(BlockHoleFacts.nestHoles_vars ctx holes hholes)m hm)as[ty ht];rewrite hh in ht;inversion ht;subst h.
  cbn[readAt closeN interp];unfold CurriedConstructorInstallation.frameAt.
  replace(0+(hiAt ctx 0-1-(ctxNumParams ctx+m)))with(k-1-m)by(unfold hiAt;lia).
  rewrite MemberHoleFrames.frame_hole by exact hm;reflexivity.
Qed.
End Applications.
End ReadFormerApplications.
Print Assumptions ReadFormerApplications.applications.
