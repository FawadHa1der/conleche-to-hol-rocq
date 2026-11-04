(** The actual positivity check's recorded infer/ensureSort calls
    establish constructor-crest grading at every pair of candidate family
    frames. Exact source bindings and their semantic context are derived
    from accepted formers and the generated prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  FormerCheckFacts BlockHoleFacts FormerLookupFacts InstalledMinorConstructor FlatConstructorInstall
  SourceClaims SourceDeclaration SourceFrame SourceVariableBindings SourceOpenBindings SourceBindingContext
  CrestBindingSyntax HoleBindingSyntax AcceptedHoleContext CtorDataExtraction FlatBlockAccess EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedCrestGrading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono SourceVariableBindings.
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
Lemma bindings:SourceOpenBindings.Bound(ctxParams ctx++holes).
Proof.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
  pose proof(AcceptedHoleContext.member_facts C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth01 types index_fields 0 first hfirst)as[hfree[hbound rest]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hn[hl[hnp[hplen hholes]]]].
  apply(HoleBindingSyntax.holes ctx holes hplen(proj1(SourceOpenBindings.closed _ _ _ _ hfree hbound hopen)));[|exact hholes].
  intros j cv info hj hf.
  pose proof(FormerLookupFacts.member _ _ _ _ _ _ _ _ _ block_run context_run unique j cv info hj hf)as hm.
  pose proof(AcceptedHoleContext.member_facts C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth01 types index_fields j cv hm)as[hf'[hb' rest']];auto.
Qed.
Lemma depth:length(ctxParams ctx++holes)=hiAt ctx 0.
Proof.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hn[hl[hnp[hplen hholes]]]].
  rewrite length_app,hplen,(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes));unfold hiAt;lia.
Qed.
Theorem graded:forall ctor nf recorded d,
  checkConstantVal ops env1 ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded d->
  forall values,HM.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->forall u,
  GradedOn cval1 env1 phi(HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
    (HM.consList(firstn(ctxNumParams ctx)values)base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros ctor nf recorded d hc hl hd values hv u.
  destruct hd as[hchecked[hn[ho[ty[s[hcrest[hinfer hsort]]]]]]];cbn[fst]in hcrest.
  rewrite hl,BlockHoleFacts.instantiateLevels_identity in hcrest.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hc)as[hfree hbound].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnp[hparams hholes]]]].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars _ _ hholes))as hholeslen.
  pose proof(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)
    (FlatBlockAccessibility.datumCrest d)(eq_sym hholeslen)ltac:(lia)hbound bindings hcrest)as hframe.
  pose proof(CrestBindingSyntax.known(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(cv_type ctor)
    (FlatBlockAccessibility.datumCrest d)(ctxParams ctx++holes)(eq_sym hholeslen)ltac:(lia)hbound
    (SourceOpenBindings.self _ bindings)hcrest)as hknown.
  rewrite depth in hframe.
  eapply(SourceBindingContext.graded env1 model1 phi ops infer_current sort_current _ _ ty s(ContextOf(ctxParams ctx++holes)));
    [exact hinfer|exact hsort|rewrite context_length;exact depth|exact hframe| |].
  - rewrite <-depth;exact(exact_bindings _ _ hknown).
  - intros rho rho'[x[y[hx[hy[-> ->]]]]];split;
      eapply AcceptedHoleContext.satisfied with(env0:=env0)(env2:=env2)(model0:=model0)(cval2:=cval2)(rawp:=rawp)(p:=p)
        (isRec:=isRec)(cvs:=cvs)(g:=g)(pre:=pre);eassumption.
Qed.
End Accepted.
End AcceptedCrestGrading.
Print Assumptions AcceptedCrestGrading.graded.
