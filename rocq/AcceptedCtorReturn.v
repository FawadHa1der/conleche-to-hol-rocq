(** Accepted source constructor checking and positivity data determine the
    actual returned member and number of indices of the retained result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FlatBlockAccess
  CtorDataExtraction CtorCheckFacts CrestReturnFacts BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedConstructorReturn.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Module DE:=ConstructorDataExtraction.
Module CF:=ConstructorCheckFacts.
Module BH:=BlockHoleFacts.
Theorem accepted_return:forall ops env0 env ctx holes cv nf cvTa c m ni sort prop large cv' sorts out d,
  length(ctxParams ctx)=ctxNumParams ctx->nestHoles ctx=Some holes->cv_lparams cv=ctxLps ctx ->
  B.findNameIdx(ctxNames ctx)c=Some m ->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf cvTa=ret(cv',sorts) ->
  DE.DatumMatches ops env ctx holes(cv,nf)out d ->
  exists ty,getAppFn(FB.datumResult d)=EFVar(ctxNumParams ctx+m)ty /\ length(getAppArgs(FB.datumResult d))=ni.
Proof.
  intros ops env0 env ctx holes cv nf cvTa c m ni sort prop large cv' sorts out d hp hh hu hm hc hd.
  destruct(CF.checkSumCtor_return ops env0 env c(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf cvTa cv' sorts hc)
    as[he[hcv hex]].
  destruct hex as[bs[body[pfvs[ptail[tfvs[ttail[fvs[rest hr]]]]]]]].
  destruct hr as[hs[hhead[hlen[hprefix hmore]]]].
  destruct hd as[[hdr hguards][hn[hout[ty0[su[hcrest[hinfer hsort]]]]]]];cbn[fst snd]in hn,hcrest.
  rewrite hu,BH.instantiateLevels_identity in hcrest;rewrite hn in hdr.
  assert(hmk:m<length(ctxNames ctx)).
  { apply B.findNameIdx_sound in hm;apply nth_error_Some;rewrite hm;discriminate. }
  destruct(proj2(BH.nestHoles_vars ctx holes hh)m hmk)as[ty hhole];exists ty.
  eapply CrestReturnFacts.nestCrest_fields_return with(np:=ctxNumParams ctx)(k:=length(ctxNames ctx))(fs:=bs)(body:=body);
    [exact hp|exact hm|exact hhole|exact hs|exact hhead|exact hprefix|exact hlen|exact hcrest|].
  replace(ctxNumParams ctx+length(ctxNames ctx))with(hiAt ctx 0)by(unfold hiAt;lia);exact hdr.
Qed.
Theorem accepted_block_return:forall p cvs find ctx holes,
  blockNestCtx p cvs find=ret(ctx,holes)->
  forall ops env0 env cv nf cvTa c m ni sort prop large cv' sorts out d,
  cv_lparams cv=ctxLps ctx->B.findNameIdx(ctxNames ctx)c=Some m ->
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf cvTa=ret(cv',sorts) ->
  DE.DatumMatches ops env ctx holes(cv,nf)out d ->
  exists ty,getAppFn(FB.datumResult d)=EFVar(ctxNumParams ctx+m)ty /\ length(getAppArgs(FB.datumResult d))=ni.
Proof.
  intros p cvs find ctx holes hb ops env0 env cv nf cvTa c m ni sort prop large cv' sorts out d hu hm hc hd.
  destruct(BH.blockNestCtx_shapes p cvs find ctx holes hb)as[hn[hl[hp[hparams hholes]]]].
  eapply accepted_return;eauto.
Qed.
End AcceptedConstructorReturn.
Print Assumptions AcceptedConstructorReturn.accepted_block_return.
