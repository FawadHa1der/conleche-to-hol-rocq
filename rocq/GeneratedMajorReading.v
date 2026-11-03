(** Actual generated index domains and named major applications. The
    source specialization is connected to the original stored telescope,
    and the installed former is applied to its evaluated parameters and
    exact opener values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc HoleMono HoleFrame TupleTower
  GeneratedMotiveReading GeneratedIHReading SpecializedTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMajorReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition parameterValues g c dep rho:=map(fun a=>interp cval env phi rho(readAt dep a))(majorArgs(nth c(genClasses g)defaultMajor)).
Definition namedFormer g c:=EConst(majorInd(nth c(genClasses g)defaultMajor))(majorLevels(nth c(genClasses g)defaultMajor)).
Theorem index_fits:forall g c dep fvs major,genMajor g c dep=Some(fvs,major)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->forall rho base ys,
  (HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))ys<->
   HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(parameterValues g c dep rho)base)ids ys).
Proof.
  intros g c dep fvs major hg hargs hfree hbound pds body ids leaf hp hi rho base ys.
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hg)as[tail[opened[ht[ho hmaj]]]].
  exact(SpecializedTelescopeDomains.closed_specialized_fit cval env phi _ _ tail pds body _ ids leaf dep fvs opened
    hargs hfree hbound hp hi ht ho rho base ys).
Qed.
Theorem major_app:forall g c dep fvs major,genMajor g c dep=Some(fvs,major)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->forall rho ys,length ys=length fvs->
  interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length fvs)major)=
  SpineModel.apps(interp cval env phi rho(namedFormer g c))(parameterValues g c dep rho++ys).
Proof.
  intros g c dep fvs major hg hargs rho ys hys.
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hg)as[tail[leaf[ht[ho ->]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hlen.
  unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,!map_app;rewrite !map_map;cbn[closeN].
  change(SpineModel.apps(interp cval env phi rho(namedFormer g c))
    (map(fun a=>interp cval env phi(HoleMonotonicity.consList ys rho)(closeN(dep+length fvs)0 a))(majorArgs(nth c(genClasses g)defaultMajor))++
     map(fun a=>interp cval env phi(HoleMonotonicity.consList ys rho)(closeN(dep+length fvs)0 a))fvs)=SpineModel.apps(interp cval env phi rho(namedFormer g c))(parameterValues g c dep rho++ys)).
  assert(hargsread:map(fun a=>interp cval env phi(HoleMonotonicity.consList ys rho)(closeN(dep+length fvs)0 a))(majorArgs(nth c(genClasses g)defaultMajor))=
    parameterValues g c dep rho).
  { apply map_ext_in;intros a ha;rewrite <-hys;exact(GeneratedIHReading.old_read C M H cval env phi a dep(hargs a ha)ys rho). }
  rewrite hargsread.
  pose proof(GeneratedIHReading.openers_read C M H cval env phi _ _ _ _ _ ho ys rho ltac:(lia))as hvars.
  rewrite <-hlen in hvars;unfold ST,readAt in hvars;unfold ST;rewrite hvars;reflexivity.
Qed.
Definition former base pds ids u(family:list V->V):=MemberHoleFrames.holeFam C M H cval env phi base pds
  (fun ps=>MemberHoleFrames.holeFam C M H cval env phi(HoleMonotonicity.consList ps base)ids
    (fun ys=>P.app C M(family ps)(TupleTowers.tupW C M u ys))).
Theorem former_app:forall base pds ids u family ps ys,HoleMonotonicity.SpineFit cval env phi base pds ps->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)ids ys->
  SpineModel.apps(former base pds ids u family)(ps++ys)=P.app C M(family ps)(TupleTowers.tupW C M u ys).
Proof.
  intros base pds ids u family ps ys hp hi;rewrite SpineModel.apps_append;unfold former;
    rewrite(MemberHoleFrames.holeFam_app C M H cval env phi pds base ps _ hp);
    exact(MemberHoleFrames.holeFam_app C M H cval env phi ids(HoleMonotonicity.consList ps base)ys _ hi).
Qed.
Theorem carrier_read:forall g c dep fvs major,genMajor g c dep=Some(fvs,major)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->forall rho base pds ids u family ys,
  length ys=length fvs->interp cval env phi rho(namedFormer g c)=former base pds ids u family->
  HoleMonotonicity.SpineFit cval env phi base pds(parameterValues g c dep rho)->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(parameterValues g c dep rho)base)ids ys->
  interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length fvs)major)=
  P.app C M(family(parameterValues g c dep rho))(TupleTowers.tupW C M u ys).
Proof.
  intros g c dep fvs major hg hargs rho base pds ids u family ys hlen hconst hp hi;
    rewrite(major_app g c dep fvs major hg hargs rho ys hlen),hconst;apply former_app;assumption.
Qed.
End Reading.
End GeneratedMajorReading.
Print Assumptions GeneratedMajorReading.index_fits.
Print Assumptions GeneratedMajorReading.carrier_read.
