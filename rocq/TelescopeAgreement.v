(** ContN2's progressive telescope agreement. Index-set and hole-family
    equalities follow extensionally from fits and lambda congruence, so
    no additional function-space extensionality principle is introduced. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  TupleTower HoleMono HoleFrame.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeAgreement.
Module HM:=HoleMonotonicity.
Fixpoint NoHoles(p:nat->Prop)(fs:list Expr):Prop:=match fs with
  |[]=>True|f::fs=>HM.NoBVar p f /\NoHoles(HM.shiftHole p)fs end.
Section Agreement.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint Equal(rho rho':nat->V)(fs:list Expr):Prop:=match fs with
  |[]=>True|f::fs=>interp cval env phi rho f=interp cval env phi rho' f /\
    forall x,Equal(push x rho)(push x rho')fs end.
Theorem fits:forall fs rho rho',Equal rho rho' fs->forall xs,
  HM.SpineFit cval env phi rho fs xs<->HM.SpineFit cval env phi rho' fs xs.
Proof.
  induction fs;intros rho rho' equal[|x xs];cbn[HM.SpineFit];try tauto.
  destruct equal as[head tail];rewrite head,IHfs by apply tail;reflexivity.
Qed.
Theorem index_set:forall fs rho rho',Equal rho rho' fs->forall level,
  TupleTowers.towerSet C M level(TupleTowers.teleOfFields C M H cval env phi rho fs)=
  TupleTowers.towerSet C M level(TupleTowers.teleOfFields C M H cval env phi rho' fs).
Proof.
  intros fs rho rho' equal level;apply(P.ext H);intro x;
    rewrite !(TupleTowers.towerSet_members C M H);split;
    intros[xs[fit hx]];exists xs;split;[|exact hx| |exact hx].
  - apply TupleTowers.fitsS_fields;apply(fits fs rho rho' equal).
    apply TupleTowers.fitsS_fields in fit;exact fit.
  - apply TupleTowers.fitsS_fields;apply(fits fs rho rho' equal).
    apply TupleTowers.fitsS_fields in fit;exact fit.
Qed.
Theorem hole_family:forall fs rho rho',Equal rho rho' fs->forall g,
  MemberHoleFrames.holeFam C M H cval env phi rho fs g=MemberHoleFrames.holeFam C M H cval env phi rho' fs g.
Proof.
  induction fs;intros rho rho' equal g;[reflexivity|].
  destruct equal as[head tail];cbn[MemberHoleFrames.holeFam];unfold ST in head;rewrite head;apply lamV_congr.
  intros x hx;apply IHfs;apply tail.
Qed.
Theorem no_holes:forall fs p rho rho',NoHoles p fs->HM.AgreeOff p rho rho'->Equal rho rho' fs.
Proof.
  induction fs;intros p rho rho' noholes agree;[exact I|].
  destruct noholes as[head tail];split.
  - exact(HM.interp_noBVar cval env phi a p rho rho' head agree).
  - intro x;apply(IHfs(HM.shiftHole p));[exact tail|exact(HM.agreeOff_push p rho rho' x agree)].
Qed.
End Agreement.
End TelescopeAgreement.
Print Assumptions TelescopeAgreement.index_set.
Print Assumptions TelescopeAgreement.hole_family.
