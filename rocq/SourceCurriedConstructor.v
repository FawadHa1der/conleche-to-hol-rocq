(** The actual constructor constant, curried over the original parameter
    telescope. Its body is the derived LFP constructor at those parameter
    values, and its membership is in the complete stored declaration type. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping SpineModel FlatPosMono HoleMono HoleAcc HoleFrame CtorReturn
  FlatTeleAcc FlatBlockAccess FlatBlockValues InductiveValues CtorDataExtraction CtorCheckFacts
  FlatConstructorInstall ParameterReading DeclaredCrestReading BlockParameterValues FormerReplacementReading SourceFlatConstructorInstall SourceClaims SourceFramedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCurriedConstructor.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Module AV:=AcceptedInductiveValues.
Module FI:=FlatConstructorInstallation.
Module IV:=InductiveValues.
Module DE:=ConstructorDataExtraction.
Module CF:=ConstructorCheckFacts.
Module PV:=BlockParameterValues.
Module PR:=ParameterTelescopeReading.
Module DR:=DeclaredConstructorReading.
Module HF:=MemberHoleFrames.
Module HM:=HoleMonotonicity.
Module HA:=HoleAccessibility.
Module FT:=FlatTelescopeAccessibility.
Module A:=Accessibility.
Module FR:=FormerReplacementReading.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FB.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Definition carrierAt params:=AV.carrier C M H cval env phi ctx w u ids params data.
Definition frameAt params:=HF.frame C M H cval env phi k u ids params(carrierAt params).
Definition constructorAt params:=AV.constructor C M H cval env phi ctx w u ids params data.
Definition curried base pds m j:=HF.holeFam C M H cval env phi base pds(fun xs=>constructorAt(HM.consList xs base)m j).
Theorem curried_app:forall base pds m j xs,HM.SpineFit cval env phi base pds xs ->
  SpineModel.apps(curried base pds m j)xs=constructorAt(HM.consList xs base)m j.
Proof. intros base pds m j xs hx;unfold curried;exact(HF.holeFam_app C M H cval env phi pds base xs _ hx). Qed.
Variable ops:CheckerOps.
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k ->forall d,In d(data m)->FB.DatumChecked ops env ctx d.
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name ->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HA.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(A.BT V)).
Theorem accepted_curried_constructor:forall p cvs find holes,
  blockNestCtx p cvs find=ret(ctx,holes) ->
  forall env0 cv nf cvTa c m j sort prop large cv' sorts out d pds body base,
  cv_lparams cv=ctxLps ctx->B.findNameIdx(ctxNames ctx)c=Some m->nth_error(data m)j=Some d ->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa=ret(cv',sorts) ->
  DE.DatumMatches ops env ctx holes(cv,nf)out d ->B.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body) ->
  WellDenoted cval env phi base(cv_type cv) ->
  (forall xs,HM.SpineFit cval env phi base pds xs->forall q,q<k->forall z,In z(data q)->
    SourceFramedReading.On env model phi(HF.accRel C M H cval env phi w k u ids(HM.consList xs base))(hiAt ctx 0)(FB.datumCrest z)) ->
  (forall xs,HM.SpineFit cval env phi base pds xs->forall q,q<k->forall z,In z(data q)->
    FT.FieldsBoundOn C M H cval env phi w(HF.accRel C M H cval env phi w k u ids(HM.consList xs base))
      (FT.readFields(hiAt ctx 0)(FB.datumInputs z))) ->
  (forall xs,HM.SpineFit cval env phi base pds xs->
    FR.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frameAt(HM.consList xs base))) ->
  curried base pds m j ∈ interp cval env phi base(cv_type cv).
Proof.
  intros p cvs find holes hb env0 cv nf cvTa c m j sort prop large cv' sorts out d pds body base hu hm hd hc hmatch hstrip hw hg hs hform.
  destruct(B.stripPis_rebuild _ _ _ _ hstrip)as[hpds hbuild].
  destruct(CF.checkSumCtor_return ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf cvTa cv' sorts hc)as[he[hcv more]].
  destruct(FI.checkConstantVal_scope ops env cv hcv)as[hfv hbv].
  destruct(PR.stripPis_bounds(ctxNumParams ctx)(cv_type cv)pds body hstrip 0 0 ltac:(lia)ltac:(lia))as[hbodyf hbodyb].
  rewrite <-hbuild in hw|-*;unfold curried;apply(IV.holeFam_mem_type C M H cval env phi pds base body _ hw).
  intros xs hxs;pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi pds base xs hxs)as hlen.
  pose proof(SourceFlatConstructorInstall.accepted_constructor_declared C M H env model phi ops ctx w u ids(HM.consList xs base)data
    normal checked(hg xs hxs)(hs xs hxs)former_arity OccChoice TupleExt TreeMeta
    p cvs find holes hb env0 cv nf cvTa c m j sort prop large cv' sorts out d pds body hu hm hd hc hmatch hstrip(hform xs hxs))as hv.
  pose proof(PV.actual_params C M H cval env phi p cvs find ctx holes hb u ids base xs(carrierAt(HM.consList xs base))ltac:(lia))as hparams.
  change(map(fun a=>interp cval env phi(frameAt(HM.consList xs base))(readAt(hiAt ctx 0)a))(ctxParams ctx)=xs)in hparams.
  change(constructorAt(HM.consList xs base)m j ∈ interp cval env phi
    (HM.consList(map(fun a=>interp cval env phi(frameAt(HM.consList xs base))(readAt(hiAt ctx 0)a))(ctxParams ctx))(frameAt(HM.consList xs base)))body)in hv.
  rewrite hparams in hv.
  assert(hebody:interp cval env phi(HM.consList xs(frameAt(HM.consList xs base)))body=interp cval env phi(HM.consList xs base)body).
  { apply(DR.interp_range_ext cval env phi body(ctxNumParams ctx));[lia|].
    intros i hi;apply ConstructorReturnReading.consList_low;lia. }
  rewrite hebody in hv;exact hv.
Qed.
End Derived.
End SourceCurriedConstructor.
Print Assumptions SourceCurriedConstructor.accepted_curried_constructor.
