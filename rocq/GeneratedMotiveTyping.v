(** Motive range typing from the actual generated prefix and installed
    former. Parameter specialization supplies index fitting; the named
    major reading supplies the actual LFP fibre. No motive typing law is
    assumed. Squashed index tuples use only proved proposition domains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc HoleMono HoleFrame FieldInvariants CtorReturn TupleTower TupleProjection CrestReading
  GeneratedMotiveReading GeneratedPrefixValues GeneratedMajorReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMotiveTyping.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Typing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem prefix_range:forall g pre c s,
  prefixBinders g=Some pre->length(genParams g)=genNumParams g->motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(genNumParams g+s)a)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->
  forall rho values,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  let sigma:=HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho in forall base u family,
  interp cval env phi sigma(GeneratedMajorReading.namedFormer g c)=GeneratedMajorReading.former C M H cval env phi base pds ids u family->
  HoleMonotonicity.SpineFit cval env phi base pds(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma)->
  forall ys,HoleMonotonicity.SpineFit cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma)base)ids ys->forall x,
  x ∈ˢ P.app C M(family(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma))(TupleTowers.tupW C M u ys)->
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[x]) ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros g pre c s hp hparams hs hargs hfree hbound pds body ids leaf hps hids rho values hv;cbn zeta.
  intros base u family hconst hpsfit ys hys x hx.
  assert(htail:forall tail,instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail->Scoped(genNumParams g+s)tail).
  { intros tail ht;apply(ConstructorCrestReading.instPisWith_scoped _(nth c(genFormerTys g)defaultExpr)tail _ hargs);[lia|exact hbound|exact ht]. }
  destruct(GeneratedPrefixValues.motive_range C M H cval env phi g pre c s hp hparams hs htail hargs rho values hv)as[fvs[major[hg hm]]].
  assert(hfit:HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho)
    (FlatTelescopeAccessibility.readFields(genNumParams g+s)(map fvarTypeD fvs))ys).
  { apply(GeneratedMajorReading.index_fits C M H cval env phi g c(genNumParams g+s)fvs major hg hargs hfree hbound pds body ids leaf hps hids _ base);exact hys. }
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)as hlen;
    rewrite ConstructorFieldInvariants.readFields_length,length_map in hlen.
  apply(hm ys hfit x).
  pose proof(GeneratedMajorReading.carrier_read C M H cval env phi g c(genNumParams g+s)fvs major hg hargs
    _ base pds ids u family ys hlen hconst hpsfit hys)as hmajor.
  unfold ST in hx;rewrite hmajor;exact hx.
Qed.
Theorem prefix_index_range:forall g pre c s,
  prefixBinders g=Some pre->length(genParams g)=genNumParams g->motiveSlot(mkClassRead(genSlots g)[])c=Some s->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(genNumParams g+s)a)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->
  forall rho values,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  let sigma:=HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho in forall base u family,
  interp cval env phi sigma(GeneratedMajorReading.namedFormer g c)=GeneratedMajorReading.former C M H cval env phi base pds ids u family->
  HoleMonotonicity.SpineFit cval env phi base pds(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma)->
  (u=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma)base)ids))->forall i x,
  i ∈ˢ TupleTowers.towerSet C M u(TupleTowers.teleOfFields C M H cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma)base)ids)->
  x ∈ˢ P.app C M(family(GeneratedMajorReading.parameterValues C M H cval env phi g c(genNumParams g+s)sigma))i->
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(TupleTowers.projList C M(length ids)i++[x]) ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros g pre c s hp hparams hs hargs hfree hbound pds body ids leaf hps hids rho values hv;cbn zeta.
  intros base u family hconst hpsfit hprop i x hi hx.
  destruct(TupleProjection.projection_fits C M H u(length ids)_ i hprop hi)as[hfit he].
  apply(prefix_range g pre c s hp hparams hs hargs hfree hbound pds body ids leaf hps hids rho values hv base u family hconst hpsfit).
  - apply(TupleTowers.fitsS_fields C M H cval env phi);exact hfit.
  - rewrite <-he;exact hx.
Qed.
End Typing.
End GeneratedMotiveTyping.
Print Assumptions GeneratedMotiveTyping.prefix_range.
Print Assumptions GeneratedMotiveTyping.prefix_index_range.
