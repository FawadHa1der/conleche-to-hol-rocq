(** Source inference of the rewritten constructor supplies a framed
    type in the exact parameter/member-hole context for every satisfying
    valuation, before selecting any particular candidate family. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  FormerCheckFacts BlockHoleFacts FlatConstructorInstall SourceClaims SourceFrame SourceContext
  SourceVariableBindings SourceOpenBindings SourceBindingContext CrestBindingSyntax
  AcceptedBlockFrames NestedRootData EnvironmentGrowth ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCrestContext.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono SourceVariableBindings SourceContext.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model1:EnvModel env1)(phi:Name->nat)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis infer_current:forall d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Theorem known:forall d,
  checkConstantVal ops env1(NestedRootData.source d)=ret tt->cv_lparams(NestedRootData.source d)=ctxLps ctx->
  NestedRootData.Checked ops env1 ctx holes d->Known(ctxParams ctx++holes)(NestedRootData.crest d).
Proof.
  intros d hc hl hd;pose proof(proj1(proj2 hd))as hcrest.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hc)as[hfree hbound].
  pose proof(AcceptedBlockFrames.bindings ops env0 env1 rawp p isRec cvs ctx holes block_run context_run unique)as hbindings.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp[hparams hholes]]]].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes))as hholeslen.
  exact(CrestBindingSyntax.known(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type(NestedRootData.source d))
    (NestedRootData.crest d)(ctxParams ctx++holes)(eq_sym hholeslen)ltac:(lia)hbound
    (SourceOpenBindings.self _ hbindings)hcrest).
Qed.
Theorem framed:forall d,
  checkConstantVal ops env1(NestedRootData.source d)=ret tt->cv_lparams(NestedRootData.source d)=ctxLps ctx->
  NestedRootData.Checked ops env1 ctx holes d->
  ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros d hc hl hd.
  destruct hd as[levels[hcrest[ty[s[trees[hinfer[hsort rest]]]]]]].
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hc)as[hfree hbound].
  assert(hbindings:SourceOpenBindings.Bound(ctxParams ctx++holes)).
  { exact(AcceptedBlockFrames.bindings ops env0 env1 rawp p isRec cvs ctx holes block_run context_run unique). }
  assert(hdepth:length(ctxParams ctx++holes)=hiAt ctx 0)by(exact(AcceptedBlockFrames.depth env1 p cvs ctx holes context_run)).
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp[hparams hholes]]]].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes))as hholeslen.
  pose proof(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type(NestedRootData.source d))
    (NestedRootData.crest d)(eq_sym hholeslen)ltac:(lia)hbound hbindings hcrest)as hframe.
  pose proof(CrestBindingSyntax.known(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type(NestedRootData.source d))
    (NestedRootData.crest d)(ctxParams ctx++holes)(eq_sym hholeslen)ltac:(lia)hbound
    (SourceOpenBindings.self _ hbindings)hcrest)as hknown.
  pose proof(exact_bindings _ _ hknown)as hbind;rewrite hdepth in hframe,hbind.
  assert(hlen:length(ContextOf(ctxParams ctx++holes))=hiAt ctx 0)by(rewrite context_length;exact hdepth).
  pose proof(SourceBindingContext.context cval1 env1 phi _ _ _ hlen hframe hbind)as[hctx hgr].
  split;[exact hframe|split;[exact hctx|]].
  intros rho hs;split;[exact(hgr rho hs)|].
  destruct(SourceBindingContext.type_in_universe env1 model1 phi ops infer_current sort_current _ _ ty s _ rho hinfer hsort hlen hframe hbind hs)as[hw hm];
    split;[exact hw|exact(IsTy_of_mem_typeU hm)].
Qed.
End Accepted.
End NestedCrestContext.
Print Assumptions NestedCrestContext.framed.
