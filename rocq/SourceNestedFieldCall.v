(** A field accepted by the full nested positivity walk supplies its actual
    semantic call path. Applying the field at fitting arguments lands in
    the computed leaf, including fresh and cached container leaves. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc NestedPosDeriv
  SourceFrame SourceClaims SourceFramedReading SourceNestedReading NestedFieldLeaf NestedFieldPathReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFieldCall.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall ctx prog dep kb e kind nf trees,
  PosD ops env ctx(field prog dep kb e kind nf)trees->SourceFrame.Frame dep e->
  exists ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf /\
    SourceFrame.Frame(dep+length ds)leaf /\NestedFieldLeaf.Leaf ctx prog leaf trees /\
    forall rho,SourceFramedReading.At env model phi rho dep e->forall f,
      f ∈ˢ interp cv env phi rho(readAt dep e)->forall ys,
      HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields dep ds)ys->
      TypeAt cv env phi(HoleMonotonicity.consList ys rho)(dep+length ds)leaf /\
      SpineModel.apps f ys ∈ˢ interp cv env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length ds)leaf).
Proof.
  intros ctx prog dep kb e kind nf trees run framed.
  destruct(NestedFieldLeaf.derived ops env ctx
    (fun d x w frame step=>SourceNestedReading.normal_frame env model phi ops normal d x w step frame)
    _ _ run framed)as[ds[leaf[path[scope shape]]]].
  exists ds,leaf;split;[exact path|split;[exact scope|split;[exact shape|]]].
  intros rho typed f element ys fitted.
  destruct(SourceNestedReading.reading env model phi ops normal ctx _ _ run rho typed)as[nf_type equal].
  apply(NestedFieldPathReading.apply_path C M H cv env phi ctx prog dep nf ds leaf path rho f nf_type).
  - exact(eq_rect _ (fun t=>f ∈ˢ t)element _ equal).
  - exact fitted.
Qed.
Theorem transported:forall ctx prog dep nf ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf->
  hiAt ctx(length prog)<=dep->forall rho substituted,
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles dep(ctxNumParams ctx)(hiAt ctx(length prog)))substituted rho->
  TypeAt cv env phi rho dep nf->forall f,f ∈ˢ interp cv env phi rho(readAt dep nf)->forall ys,
  HoleMonotonicity.SpineFit cv env phi substituted(FlatTelescopeAccessibility.readFields dep ds)ys->
  TypeAt cv env phi(HoleMonotonicity.consList ys rho)(dep+length ds)leaf /\
  SpineModel.apps f ys ∈ˢ interp cv env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length ds)leaf).
Proof.
  intros ctx prog dep nf ds leaf path depth rho substituted agree typed f element ys fitted.
  apply(NestedFieldPathReading.apply_path C M H cv env phi ctx prog dep nf ds leaf path rho f typed element ys).
  exact(NestedFieldPathReading.fit_congr C M H cv env phi ctx prog dep nf ds leaf path depth substituted rho agree ys fitted).
Qed.
End Reading.
End SourceNestedFieldCall.
Print Assumptions SourceNestedFieldCall.checked.
Print Assumptions SourceNestedFieldCall.transported.
