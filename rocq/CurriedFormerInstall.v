(** Actual stored former values over both parameters and indices. Their
    parameter-application equations discharge canonical crest replacement
    once those exact values are assigned to the member constants. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping SpineModel HoleMono HoleFrame
  FlatBlockAccess FlatBlockValues InductiveValues BlockHoleFacts BlockParameterValues FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module CurriedFormerInstallation.
Import BlockInstallation BlockPositivity OpenTyping.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Module AV:=AcceptedInductiveValues.
Module IV:=InductiveValues.
Module HF:=MemberHoleFrames.
Module HM:=HoleMonotonicity.
Module BH:=BlockHoleFacts.
Module PV:=BlockParameterValues.
Module FR:=FormerReplacementReading.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FB.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Definition carrierAt params:=AV.carrier C M H cval env phi ctx w u ids params data.
Definition frameAt params:=HF.frame C M H cval env phi k u ids params(carrierAt params).
Definition formerAt params m:=AV.former C M H cval env phi ctx w u ids params data m.
Definition curried base pds m:=HF.holeFam C M H cval env phi base pds(fun xs=>formerAt(HM.consList xs base)m).
Theorem curried_app:forall base pds m xs,HM.SpineFit cval env phi base pds xs ->
  SpineModel.apps(curried base pds m)xs=formerAt(HM.consList xs base)m.
Proof. intros base pds m xs hx;unfold curried;exact(HF.holeFam_app C M H cval env phi pds base xs _ hx). Qed.
Theorem curried_mem:forall base pds m s,m<k->Level_eval phi s=w ->
  curried base pds m ∈ interp cval env phi base(B.mkPis pds(B.mkPis(ids m)(ESort s))).
Proof.
  intros base pds m s hm hw.
  assert(hl:forall rho,IV.piFields C M H cval env phi rho(ids m)(fun _=>typeU w)=interp cval env phi rho(B.mkPis(ids m)(ESort s))).
  { intro rho;rewrite <-hw;exact(IV.piFields_interp C M H cval env phi(ids m)rho(ESort s)). }
  pose proof(IV.holeFam_mem_piFields C M H cval env phi pds base(fun rho=>interp cval env phi rho(B.mkPis(ids m)(ESort s)))
    (fun xs=>formerAt(HM.consList xs base)m))as ht.
  assert(hmemb:forall xs,HM.SpineFit cval env phi base pds xs ->
    formerAt(HM.consList xs base)m ∈ interp cval env phi(HM.consList xs base)(B.mkPis(ids m)(ESort s))).
  { intros xs hx;rewrite <-hl;apply(AV.former_mem C M H cval env phi ctx w u ids(HM.consList xs base)data m hm). }
  assert(hty:forall xs,HM.SpineFit cval env phi base pds xs ->IsTy(interp cval env phi(HM.consList xs base)(B.mkPis(ids m)(ESort s)))).
  { intros xs hx;rewrite <-hl;apply(IV.piFields_isTy C M H cval env phi);intros;apply IsTy_typeU. }
  specialize(ht hmemb hty);unfold ST in ht;rewrite IV.piFields_interp in ht;exact ht.
Qed.
Theorem installed_former_applications:forall p cvs find holes,blockNestCtx p cvs find=ret(ctx,holes) ->
  forall base pds xs,length xs=ctxNumParams ctx->HM.SpineFit cval env phi base pds xs ->
  (forall m c,nth_error(ctxNames ctx)m=Some c ->
    interp cval env phi(frameAt(HM.consList xs base))(EConst c(map LParam(ctxLps ctx)))=curried base pds m) ->
  FR.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frameAt(HM.consList xs base)).
Proof.
  intros p cvs find holes hb base pds xs hlen hx hvalues m c h hm hh.
  rewrite(hvalues m c hm).
  pose proof(PV.actual_params C M H cval env phi p cvs find ctx holes hb u ids base xs(carrierAt(HM.consList xs base))hlen)as hp.
  change(map(fun a=>interp cval env phi(frameAt(HM.consList xs base))(readAt(hiAt ctx 0)a))(ctxParams ctx)=xs)in hp.
  rewrite hp,curried_app by exact hx.
  destruct(BH.blockNestCtx_shapes p cvs find ctx holes hb)as[h1[h2[h3[hparams hholes]]]].
  assert(hmk:m<k)by(apply nth_error_Some;rewrite hm;discriminate).
  destruct(proj2(BH.nestHoles_vars ctx holes hholes)m hmk)as[ty ht];rewrite hh in ht;inversion ht;subst h.
  cbn[readAt closeN interp];unfold frameAt.
  replace(0+(hiAt ctx 0-1-(ctxNumParams ctx+m)))with(k-1-m)by(unfold hiAt;lia).
  rewrite HF.frame_hole by exact hmk;reflexivity.
Qed.
End Derived.
End CurriedFormerInstallation.
Print Assumptions CurriedFormerInstallation.curried_mem.
Print Assumptions CurriedFormerInstallation.installed_former_applications.
