(** Full nested constructor payloads fit the original raw telescope.
    Actual crest replacement, source-normalization readings and parameter
    evaluation supply every transport, including proposition fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  NestedRootData BlockHoleFacts BlockParameterValues FormerReplacementReading SourceClaims SourceFramedReading
  SourceNestedRawFieldDomains SourceFrame SourceConstants SourceDeclaration NormalTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedRawPayload.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Payload.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (u:nat->nat)(ids:nat->list Expr)(base:nat->V)(ps:list V)(candidate:nat->V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params candidate).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Theorem fit:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->length ps=ctxNumParams ctx->
  forall cv nf d,checkConstantVal ops env cv=ret tt->cv_lparams cv=ctxLps ctx->
  NestedRootData.Matches ops env ctx holes(cv,nf)d->
  SourceFramedReading.At env model phi frame(hiAt ctx 0)(NestedRootData.crest d)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  forall pds body fs leaf,InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,body)->
  InductiveBlocks.stripPis nf body=Some(fs,leaf)->forall xs,
  HoleMonotonicity.SpineFit cval env phi frame(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))xs->
  HoleMonotonicity.SpineFit cval env phi params fs xs.
Proof.
  intros p cvs holes context paramLen cv nf d checked levels matching typed applications pds body fs leaf strip fields xs fitted.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[lps[np[paramsLen holeRun]]]].
  destruct(SourceDeclaration.checked_scope _ _ _ checked)as[declared[closed bounded]].
  assert(free:fvarRange(cv_type cv)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 closed));lia. }
  destruct matching as[source[count[unique[crest[ty[sv[trees[infer[sort[walk rest]]]]]]]]]].
  cbn[fst snd]in source,count;rewrite source,levels,BlockHoleFacts.instantiateLevels_identity in crest.
  rewrite count in walk.
  pose proof(SourceNestedRawFieldDomains.reading C M H env model phi ops ctx[] normal
    (ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type cv)(NestedRootData.crest d)
    (hiAt ctx 0)frame(eq_sym(proj1(BlockHoleFacts.nestHoles_vars ctx holes holeRun)))applications
    (BlockHoleFacts.blockNestCtx_images_closed p cvs(Env_find env)ctx holes context)free bounded crest typed
    pds body nf fs leaf(NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d)trees
    ltac:(rewrite paramsLen;exact strip)fields walk base)as reading.
  pose proof(eq_ind _ (fun values=>NormalTelescopeDomains.TypedReads cval env phi frame
    (HoleMonotonicity.consList values base)(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))fs)
    reading ps(BlockParameterValues.actual_params C M H cval env phi p cvs(Env_find env)ctx holes context u ids base ps candidate paramLen))as raw.
  exact(proj1(NormalTelescopeDomains.fit_transfer cval env phi _ fs frame params raw xs)fitted).
Qed.
End Payload.
End SourceNestedRawPayload.
Print Assumptions SourceNestedRawPayload.fit.
