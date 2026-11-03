(** Motive values and their range typing come from fitting arguments to
    the exact generated prefix. The motive binder and its type are read
    from prefixBinders/motiveSlot, not supplied by a recursor model kit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono FlatTeleAcc
  MotiveSlotFacts GeneratedMotiveReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedPrefixValues.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem fit_lookup:forall fs dep rho xs,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)xs->
  forall j ty,nth_error fs j=Some ty->exists v,nth_error xs j=Some v /\
  v ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn j xs)rho)(readAt(dep+j)ty).
Proof.
  induction fs as[|a fs ih];intros dep rho[|x xs]hf j ty hj;try(destruct j;discriminate);try contradiction.
  destruct hf as[hx hxs];destruct j as[|j];cbn[nth_error]in hj.
  - inversion hj;subst;exists x;split;[reflexivity|rewrite Nat.add_0_r;exact hx].
  - destruct(ih(S dep)(push x rho)xs hxs j ty hj)as[v[hv ht]].
    exists v;split;[exact hv|cbn[firstn HoleMonotonicity.consList];replace(dep+S j)with(S dep+j)by lia;exact ht].
Qed.
Theorem motive_member:forall g pre c s,prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->forall rho values,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  exists ty,motiveTy g c(genNumParams g+s)=Some ty /\
  nth(genNumParams g+s)values(P.pt C M) ∈ˢ interp cval env phi
    (HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho)(readAt(genNumParams g+s)ty).
Proof.
  intros g pre c s hp hparams hs rho values hfit.
  destruct(MotiveSlotFacts.prefix_motive g pre c s hp hparams hs)as[ty[ht hm]].
  destruct(fit_lookup pre 0 rho values hfit _ ty ht)as[v[hv hmem]].
  exists ty;split;[exact hm|rewrite(nth_error_nth _ _ (P.pt C M)hv);exact hmem].
Qed.
Theorem motive_range:forall g pre c s,prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  (forall tail,instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail->Scoped(genNumParams g+s)tail)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(genNumParams g+s)a)->
  forall rho values,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  exists fvs major,genMajor g c(genNumParams g+s)=Some(fvs,major) /\
  let prefix:=HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho in forall xs,
  HoleMonotonicity.SpineFit cval env phi prefix(FlatTelescopeAccessibility.readFields(genNumParams g+s)(map fvarTypeD fvs))xs->forall v,
  v ∈ˢ interp cval env phi(HoleMonotonicity.consList xs prefix)(readAt(genNumParams g+s+length fvs)major)->
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(xs++[v]) ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros g pre c s hp hparams hs htail hargs rho values hfit.
  destruct(motive_member g pre c s hp hparams hs rho values hfit)as[ty[ht hmem]].
  destruct(GeneratedMotiveReading.generated_motive_apply C M H cval env phi g c(genNumParams g+s)ty ht htail hargs)
    as[fvs[major[hg happ]]].
  exists fvs,major;split;[exact hg|];cbn zeta;intros xs hx v hv.
  exact(happ _ _ hmem xs hx v hv).
Qed.
End Values.
End GeneratedPrefixValues.
Print Assumptions GeneratedPrefixValues.motive_range.
