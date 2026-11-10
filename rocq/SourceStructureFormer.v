(** A member of a saturated nonindexed former supplies its parameter fit
    and actual carrier membership. Ill-fitting application branches are
    ruled out by membership and typehood, including the Prop regime. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity HoleMono HoleFrame FlatBlockAccess FlatBlockValues
  CurriedFormerInstall SpineModel TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStructureFormer.
Import BlockInstallation BlockPositivity.
Section Former.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Theorem saturated:forall base pds m args,
  ids m=[]->length args=length pds->
  IsTy(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args)->
  forall x,x ∈ˢ SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args->
  HoleMonotonicity.SpineFit cval env phi base pds args /\
  x ∈ˢ P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList args base)m)
    (TupleTowers.tupW C M(u m)[]).
Proof.
  intros base pds m args hidx hlen hty x hx.
  destruct(MemberHoleFrames.holeFam_full C M H cval env phi pds base args
    (fun xs=>CurriedFormerInstallation.formerAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList xs base)m)hlen)
    as[[hfit happ]|[hfit[hempty|hpoint]]].
  - split;[exact hfit|].
    change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args=
      CurriedFormerInstallation.formerAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList args base)m)in happ.
    rewrite happ in hx;unfold CurriedFormerInstallation.formerAt,AcceptedInductiveValues.former,MemberHoleFrames.holeVal in hx;
      rewrite hidx in hx;exact hx.
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args=P.empty C M)in hempty.
    rewrite hempty in hx;exfalso;exact(P.not_mem_empty M H x hx).
  - change(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args=P.pt C M)in hpoint.
    exfalso;exact(@IsTy_ne_pt V ST _ hty hpoint).
Qed.
End Former.
End SourceStructureFormer.
Print Assumptions SourceStructureFormer.saturated.
