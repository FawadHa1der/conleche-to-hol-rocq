(** Actual prefix motives in the constructor model have the required range
    on the earlier checked model's index fibres. Telescope readings move
    through finite semantic equality; the installed former family does not. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono FlatTeleAcc
  TupleTower TupleProjection GeneratedMajorReading GeneratedMotiveTyping InductiveValueTransfer FrozenFormerReading.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingMotiveTyping.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Section Typing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Theorem prefix_range:forall g pre c s,
  prefixBinders g=Some pre->length(genParams g)=genNumParams g->motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(genNumParams g+s)a)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi pds->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi ids->
  forall rho values,HoleMonotonicity.SpineFit cval' env' phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  let sigma:=HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho in forall base u family,
  interp cval' env' phi sigma(GeneratedMajorReading.namedFormer g c)=GeneratedMajorReading.former C M H cval env phi base pds ids u family->
  HoleMonotonicity.SpineFit cval env phi base pds(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma)->
  forall ys,HoleMonotonicity.SpineFit cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma)base)ids ys->forall x,
  x ∈ˢ P.app C M(family(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma))(TupleTowers.tupW C M u ys)->
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[x]) ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros g pre c s hp hparams hs hargs hfree hbound pds body ids leaf hps hids hpds hidsread rho values hv;cbn zeta.
  intros base u family hconst hpsfit ys hys x hx.
  apply(GeneratedMotiveTyping.prefix_range C M H cval' env' phi g pre c s hp hparams hs hargs hfree hbound
    pds body ids leaf hps hids rho values hv base u family).
  - unfold ST in hconst|-*;rewrite hconst;apply FrozenFormerReading.transfer;assumption.
  - apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi pds hpds _ base base(fun _=>eq_refl));exact hpsfit.
  - apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi ids hidsread _ _ _(fun _=>eq_refl));exact hys.
  - exact hx.
Qed.
Theorem prefix_index_range:forall g pre c s,
  prefixBinders g=Some pre->length(genParams g)=genNumParams g->motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(genNumParams g+s)a)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi pds->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi ids->
  forall rho values,HoleMonotonicity.SpineFit cval' env' phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  let sigma:=HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho in forall base u family,
  interp cval' env' phi sigma(GeneratedMajorReading.namedFormer g c)=GeneratedMajorReading.former C M H cval env phi base pds ids u family->
  HoleMonotonicity.SpineFit cval env phi base pds(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma)->
  (u=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma)base)ids))->forall i x,
  i ∈ˢ TupleTowers.towerSet C M u(TupleTowers.teleOfFields C M H cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma)base)ids)->
  x ∈ˢ P.app C M(family(GeneratedMajorReading.parameterValues C M H cval' env' phi g c(genNumParams g+s)sigma))i->
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(TupleTowers.projList C M(length ids)i++[x]) ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros g pre c s hp hparams hs hargs hfree hbound pds body ids leaf hps hids hpds hidsread rho values hv;cbn zeta.
  intros base u family hconst hpsfit hprop i x hi hx.
  destruct(TupleProjection.projection_fits C M H u(length ids)_ i hprop hi)as[hfit he].
  apply(prefix_range g pre c s hp hparams hs hargs hfree hbound pds body ids leaf hps hids hpds hidsread rho values hv base u family hconst hpsfit).
  - apply(TupleTowers.fitsS_fields C M H cval env phi);exact hfit.
  - rewrite <-he;exact hx.
Qed.
End Typing.
End GrowingMotiveTyping.
Print Assumptions GrowingMotiveTyping.prefix_index_range.
