(** A member of a saturated indexed former supplies both parameter and
    index fits in the frozen declaration model. The inhabited, typed result
    excludes the two off-domain readings even for Prop-valued families. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity HoleMono HoleFrame FlatBlockAccess FlatBlockValues
  CurriedFormerInstall SpineModel TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexedFormer.
Import BlockInstallation BlockPositivity.
Section Former.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Theorem saturated:forall base pds m ps is,
  length ps=length pds->length is=length(ids m)->
  IsTy(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)(ps++is))->
  forall x,x ∈ˢ SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)(ps++is)->
  HoleMonotonicity.SpineFit cval env phi base pds ps /\
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)(ids m)is /\
  x ∈ˢ P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base)m)
    (TupleTowers.tupW C M(u m)is).
Proof.
  intros base pds m ps is hp hi ht x hx.
  rewrite SpineModel.apps_append in ht,hx.
  destruct(MemberHoleFrames.holeFam_full C M H cval env phi pds base ps
    (fun xs=>CurriedFormerInstallation.formerAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList xs base)m)hp)
    as[[hps hread]|[hbad[hempty|hpoint]]].
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)ps=
      CurriedFormerInstallation.formerAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base)m)in hread.
    rewrite hread in ht,hx.
    unfold CurriedFormerInstallation.formerAt,AcceptedInductiveValues.former,MemberHoleFrames.holeVal in ht,hx.
    change(x ∈ˢ SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi(HoleMonotonicity.consList ps base)(ids m)
      (fun ys=>P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base)m)
        (TupleTowers.tupW C M(u m)ys)))is)in hx.
    change(IsTy(SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi(HoleMonotonicity.consList ps base)(ids m)
      (fun ys=>P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base)m)
        (TupleTowers.tupW C M(u m)ys)))is))in ht.
    destruct(MemberHoleFrames.holeFam_full C M H cval env phi(ids m)(HoleMonotonicity.consList ps base)is
      (fun ys=>P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base)m)
        (TupleTowers.tupW C M(u m)ys))hi)as[[his hv]|[hbad[he|he]]].
    + split;[exact hps|split;[exact his|]].
      exact(eq_rect _ (fun T=>x ∈ˢ T)hx _ hv).
    + exfalso;exact(P.not_mem_empty M H x(eq_rect _ (fun T=>x ∈ˢ T)hx _ he)).
    + exfalso;exact(@IsTy_ne_pt V ST _ (eq_rect _ IsTy ht _ he)eq_refl).
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)ps=P.empty C M)in hempty.
    rewrite hempty in hx;change(x ∈ˢ SpineModel.apps(P.empty C M)is)in hx;
    pose proof(eq_rect _ (fun T=>x ∈ˢ T)hx _ (MemberHoleFrames.apps_empty C M H is))as hx0;exfalso;exact(P.not_mem_empty M H x hx0).
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)ps=P.pt C M)in hpoint.
    rewrite hpoint in ht;exfalso;exact(@IsTy_ne_pt V ST _
      (eq_rect _ IsTy ht _ (@SpineModel.apps_pt V ST is))eq_refl).
Qed.
End Former.
End SourceIndexedFormer.
Print Assumptions SourceIndexedFormer.saturated.
