(** The actual source crest and field walk relate raw constructor fields
    and retained carrier fields in both directions. In particular, runtime
    full constructor certificates recover the retained fitted payload even
    when its constructor value is the proof point. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame
  FlatBlockAccess FlatBlockValues CtorDataExtraction BlockHoleFacts BlockParameterValues
  FormerReplacementReading SourceClaims SourceFramedReading SourceRawFieldDomains
  SourceFrame SourceConstants SourceDeclaration NormalTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorPayloadDomains.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Payload.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(ps:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params carrier).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Theorem domains:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->length ps=ctxNumParams ctx->
  forall cv nf recorded d,checkConstantVal ops env cv=ret tt->cv_lparams cv=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  forall pds body fs leaf,InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body)->
  InductiveBlocks.stripPis nf body=Some(fs,leaf)->
  NormalTelescopeDomains.TypedReads cval env phi frame params(FlatBlockAccessibility.normalFields ctx d)fs.
Proof.
  intros p cvs holes hc hps cv nf recorded d hcheck hl hmatch annotated applications pds body fs leaf hp hf.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hc)as[hn[hu[hnp[hplen hholes]]]].
  destruct(SourceDeclaration.checked_scope _ _ _ hcheck)as[hls[hfree hbound]].
  assert(hfvar:fvarRange(cv_type cv)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 hfree));lia. }
  destruct hmatch as[[hfields hguards][hN[hout[ty[s[hcrest hinfer]]]]]];cbn[fst snd]in hN,hcrest.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  assert(hrel:rel frame frame).
  { apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params carrier).
    apply(Tuples.lfpTuple_mem C M H). }
  pose proof(proj1(proj2 annotated frame frame hrel))as htyped.
  pose proof(SourceRawFieldDomains.reading C M H env model phi ops ctx[] normal
    (ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)(FlatBlockAccessibility.datumCrest d)
    (hiAt ctx 0)frame(eq_sym(proj1(BlockHoleFacts.nestHoles_vars ctx holes hholes)))applications
    (BlockHoleFacts.blockNestCtx_images_closed p cvs(Env_find env)ctx holes hc)hfvar hbound hcrest htyped
    pds body nf fs leaf(FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)
    (FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d)
    ltac:(rewrite hplen;exact hp)hf ltac:(rewrite <-hN;exact hfields)base)as hread.
  change(NormalTelescopeDomains.TypedReads cval env phi frame
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi frame(readAt(hiAt ctx 0)a))(ctxParams ctx))base)
    (FlatBlockAccessibility.normalFields ctx d)fs)in hread.
  pose proof(eq_ind _ (fun values=>NormalTelescopeDomains.TypedReads cval env phi frame
    (HoleMonotonicity.consList values base)(FlatBlockAccessibility.normalFields ctx d)fs)hread ps
    (BlockParameterValues.actual_params C M H cval env phi p cvs(Env_find env)ctx holes hc u ids base ps carrier hps))as hraw.
  exact hraw.
Qed.
Theorem fits:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->length ps=ctxNumParams ctx->
  forall cv nf recorded d,checkConstantVal ops env cv=ret tt->cv_lparams cv=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  forall pds body fs leaf,InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body)->
  InductiveBlocks.stripPis nf body=Some(fs,leaf)->
  forall xs,HoleMonotonicity.SpineFit cval env phi frame(FlatBlockAccessibility.normalFields ctx d)xs<->
    HoleMonotonicity.SpineFit cval env phi params fs xs.
Proof.
  intros p cvs holes hc hps cv nf recorded d hcheck hl hmatch annotated applications pds body fs leaf hp hf xs.
  apply NormalTelescopeDomains.fit_transfer.
  exact(domains p cvs holes hc hps cv nf recorded d hcheck hl hmatch annotated applications pds body fs leaf hp hf).
Qed.
End Payload.
End SourceConstructorPayloadDomains.
Print Assumptions SourceConstructorPayloadDomains.domains.
Print Assumptions SourceConstructorPayloadDomains.fits.
