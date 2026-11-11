(** The accepted raw return guard determines the member and index arity
    after the complete nested positivity telescope. No flat-kind premise
    is used: each telescope step opens the original dependent body. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity NestedPosDeriv NestedRootData
  CtorCheckFacts CrestReturnFacts BlockHoleFacts ParameterReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorReturn.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Result j:=match j with
 |tele _ _ nf _ crest _ _ res=>forall fs body i ty ni,
   InductiveBlocks.stripPis nf crest=Some(fs,body)->getAppFn body=EFVar i ty->length(getAppArgs body)=ni->
   getAppFn res=EFVar i ty/\length(getAppArgs res)=ni
 |_=>True end.
Theorem derived:forall ops env ctx j ts,PosD ops env ctx j ts->Result j.
Proof.
  intros ops env ctx j ts deriv;induction deriv;cbn[Result];try exact I.
  - intros fs body i ty ni strip head count;cbn[InductiveBlocks.stripPis]in strip;inversion strip;subst;auto.
  - intros fs body i ty ni strip head count;cbn[InductiveBlocks.stripPis]in strip.
    destruct(InductiveBlocks.stripPis nf b)as[[gs z]|]eqn:tail;try discriminate;inversion strip;subst fs z.
    destruct(ParameterTelescopeReading.stripPis_instantiate1 nf b gs body tail(EFVar(base+j)a)0)as[ds opened];cbn[Nat.add]in opened.
    destruct(CrestReturnFacts.instantiate_return body i ty head(EFVar(base+j)a)nf)as[head0 count0].
    eapply IHderiv2;[exact opened|exact head0|rewrite count0;exact count].
Qed.
Theorem accepted:forall ops env0 env ctx holes cv nf cvTa c m ni sort prop large cv' sorts d,
  length(ctxParams ctx)=ctxNumParams ctx->nestHoles ctx=Some holes->cv_lparams cv=ctxLps ctx->
  InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf cvTa=ret(cv',sorts)->
  NestedRootData.Matches ops env ctx holes(cv,nf)d->
  exists ty,getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty/\length(getAppArgs(NestedRootData.result d))=ni.
Proof.
  intros ops env0 env ctx holes cv nf cvTa c m ni sort prop large cv' sorts d params holes_run levels member checked matching.
  destruct(ConstructorCheckFacts.checkSumCtor_return ops env0 env c(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf cvTa cv' sorts checked)
    as[env_same[header[bs[body[pfvs[ptail[tfvs[ttail[fvs[rest guards]]]]]]]]]].
  destruct guards as[strip[head[count[prefix more]]]].
  destruct matching as[source[arity[unique[crest[ti[sv[trees[infer[ensure[deriv remainder]]]]]]]]]];cbn[fst snd]in source,arity.
  rewrite source,levels,BlockHoleFacts.instantiateLevels_identity in crest.
  assert(bound:m<length(ctxNames ctx)).
  { apply InductiveBlocks.findNameIdx_sound in member;apply nth_error_Some;rewrite member;discriminate. }
  destruct(proj2(BlockHoleFacts.nestHoles_vars ctx holes holes_run)m bound)as[ty hole];exists ty.
  destruct(CrestReturnFacts.nestCrest_return(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)(NestedRootData.crest d)
    (ctxNumParams ctx)nf ni c m ty bs body params member hole strip head prefix count crest)as[gs[result[stripped[head0 count0]]]].
  rewrite arity in deriv;exact(derived ops env ctx _ _ deriv gs result(ctxNumParams ctx+m)ty ni stripped head0 count0).
Qed.
Theorem block:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  forall ops env0 env cv nf cvTa c m ni sort prop large cv' sorts d,
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf cvTa=ret(cv',sorts)->
  NestedRootData.Matches ops env ctx holes(cv,nf)d->
  exists ty,getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty/\length(getAppArgs(NestedRootData.result d))=ni.
Proof.
  intros p cvs find ctx holes context ops env0 env cv nf cvTa c m ni sort prop large cv' sorts d levels member checked matching.
  destruct(BlockHoleFacts.blockNestCtx_shapes p cvs find ctx holes context)as[names[lps[np[params holes_run]]]].
  eapply accepted;eauto.
Qed.
End NestedConstructorReturn.
Print Assumptions NestedConstructorReturn.block.
