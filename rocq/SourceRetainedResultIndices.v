(** The retained positivity result and the original stored constructor
    return have the same semantic index vector under fitted parameter
    values. This follows the executed crest replacement and field opening;
    no index-tuple or former-value injectivity is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame
  FlatBlockAccess FlatBlockValues CtorDataExtraction BlockHoleFacts BlockParameterValues CtorCheckFacts
  FormerReplacementReading SourceFrame SourceFramedReading SourceConstants SourceDeclaration
  NormalTelescopeDomains CrestResultReading ParameterReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRetainedResultIndices.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(ps:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params carrier).
Theorem reading:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->length ps=ctxNumParams ctx->
  forall source name m ni prop large cv nf former out sorts recorded d,
  checkSumCtor ops source env name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large cv nf former=ret(out,sorts)->
  cv_lparams cv=ctxLps ctx->m<length(ctxNames ctx)->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  exists fields body,InductiveBlocks.stripPis(ctxNumParams ctx+nf)(cv_type cv)=Some(fields,body) /\
    getAppFn body=EConst name(map LParam(ctxLps ctx)) /\
    forall xs,length xs=nf->
    map(interp cval env phi(HoleMonotonicity.consList xs frame))(FlatBlockAccessibility.resultIndices ctx d)=
    map(interp cval env phi(HoleMonotonicity.consList xs params))(skipn(ctxNumParams ctx)(getAppArgs body)).
Proof.
  intros p cvs holes hc hps source name m ni prop large cv nf former out sorts recorded d hctor hl hm hmember hmatch hfr applications.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor)
    as[he[hchecked[fields[body[pfvs[ptail[tfvs[ttail[fvs[rest[hs[hh[hlen[hp more]]]]]]]]]]]]]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hc)as[hn[hu[hnp[hplen hholes]]]].
  destruct(SourceDeclaration.checked_scope _ _ _ hchecked)as[hls[hfree hbound]].
  assert(hfvar:fvarRange(cv_type cv)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 hfree));lia. }
  destruct hmatch as[[hfields hguards][hN[hout[ty[s[hcrest hinfer]]]]]];cbn[fst snd]in hN,hcrest.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(BlockHoleFacts.nestHoles_vars ctx holes hholes)as[hholength hvars].
  destruct(hvars m hm)as[hty hhole].
  destruct(NormalTelescopeDomains.fieldsD_opened ops env ctx[] _ _ _ _ _ _ _ hfields)as[opened[hopen htypes]].
  exists fields,body;split;[exact hs|split;[exact hh|intros xs hx]].
  unfold FlatBlockAccessibility.resultIndices;rewrite map_map.
  rewrite <-hN in hx.
  pose proof(CrestResultReading.opened_indices cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
    (cv_type cv)(FlatBlockAccessibility.datumCrest d)(hiAt ctx 0)frame(FlatBlockAccessibility.datumN d)name m hty
    fields body opened(FlatBlockAccessibility.datumResult d)(eq_sym hholength)applications
    (BlockHoleFacts.blockNestCtx_images_closed p cvs(Env_find env)ctx holes hc)hfvar hbound hmember
    ltac:(rewrite hplen;exact hhole)ltac:(rewrite hplen,hN;exact hs)hh
    ltac:(rewrite hplen,hN;exact hp)hcrest(SourceFramedReading.scope _ _ hfr)hopen xs base hx)as hread.
  rewrite hplen in hread.
  exact(eq_ind _ (fun values=>
    map(fun a=>interp cval env phi(HoleMonotonicity.consList xs frame)
      (readAt(hiAt ctx 0+FlatBlockAccessibility.datumN d)a))(getAppArgs(FlatBlockAccessibility.datumResult d))=
    map(interp cval env phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base)))
      (skipn(ctxNumParams ctx)(getAppArgs body)))hread ps
    (BlockParameterValues.actual_params C M H cval env phi p cvs(Env_find env)ctx holes hc u ids base ps carrier hps)).
Qed.
End Reading.
End SourceRetainedResultIndices.
Print Assumptions SourceRetainedResultIndices.reading.
