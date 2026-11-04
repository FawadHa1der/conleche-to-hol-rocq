(** Source inference of the rewritten constructor supplies a framed
    type in the exact parameter/member-hole context for every satisfying
    valuation, before selecting any particular candidate family. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  FormerCheckFacts BlockHoleFacts FlatConstructorInstall SourceClaims SourceFrame SourceContext
  SourceVariableBindings SourceOpenBindings SourceBindingContext CrestBindingSyntax
  AcceptedCrestGrading CtorDataExtraction FlatBlockAccess EnvironmentGrowth ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedCrestContext.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono SourceVariableBindings SourceContext.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(ids:nat->list Expr)(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis infer_current:forall d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Theorem framed:forall ctor nf recorded d,
  checkConstantVal ops env1 ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded d->
  ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros ctor nf recorded d hc hl hd.
  destruct hd as[hchecked[hn[ho[ty[s[hcrest[hinfer hsort]]]]]]];cbn[fst]in hcrest.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hc)as[hfree hbound].
  assert(hbindings:SourceOpenBindings.Bound(ctxParams ctx++holes)).
  { eapply AcceptedCrestGrading.bindings with(env0:=env0)(model0:=model0)(model1:=model1)(rawp:=rawp)(isRec:=isRec)(ids:=ids);eassumption. }
  assert(hdepth:length(ctxParams ctx++holes)=hiAt ctx 0)by(eapply AcceptedCrestGrading.depth;eassumption).
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp[hparams hholes]]]].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes))as hholeslen.
  pose proof(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)
    (FlatBlockAccessibility.datumCrest d)(eq_sym hholeslen)ltac:(lia)hbound hbindings hcrest)as hframe.
  pose proof(CrestBindingSyntax.known(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)
    (FlatBlockAccessibility.datumCrest d)(ctxParams ctx++holes)(eq_sym hholeslen)ltac:(lia)hbound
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
End AcceptedCrestContext.
Print Assumptions AcceptedCrestContext.framed.
