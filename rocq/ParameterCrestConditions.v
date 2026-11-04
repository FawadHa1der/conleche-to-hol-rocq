(** Actual recorded inference and field-universe checks supply crest
    grading and field sizing at any parameter spine fitting the stored
    former telescopes. This interface applies before any recursor exists. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  FormerCheckFacts SourceClaims SourceVariableBindings SourceFrame SourceContext ParameterContextBridge
  FieldWalkFacts FlatBlockAccess CtorDataExtraction EnvironmentGrowth
  AbsoluteFieldChecks AcceptedCrestContext ParameterHoleContext RetainedFieldBounds.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterCrestConditions.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono SourceVariableBindings.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis infer_current:forall d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Hypothesis whnf:WhnfTypeReading cval1 env1 phi ops.
Hypothesis whnf_current:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Theorem graded:forall ctor nf recorded d,
  checkConstantVal ops env1 ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded d->
  forall values,
  (forall m cv,nth_error cvs m=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->forall u,
  GradedOn cval1 env1 phi(HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
    (HM.consList values base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros ctor nf recorded d hc hl hd values hv u.
  assert(hframed:ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply AcceptedCrestContext.framed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(ids:=ids)(ctor:=ctor)(nf:=nf)(recorded:=recorded)(g:=mkClassGen(ctxNumParams ctx)[] [] [] [] [] LZero []);try eassumption;reflexivity. }
  destruct hframed as[hframe[hctx hsem]].
  pose proof(ParameterHoleContext.satisfied C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids base
    block_run context_run unique growth01 types index_fields values hv)as hsat.
  intros rho rho'[x[y[hx[hy[-> ->]]]]];split;[exact(proj2(hsem _ (hsat u x hx)))|exact(proj2(hsem _ (hsat u y hy)))].
Qed.
Theorem sized:forall cs os j ctor nf recorded d,
  checkAbsCtorSorts ops env1 ctx cs os=ret tt->nth_error cs j=Some(ctor,nf)->nth_error os j=Some recorded->
  checkConstantVal ops env1 ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded d->
  forall values,
  (forall m cv,nth_error cvs m=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->forall u,
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))
    (HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
      (HM.consList values base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros cs os j ctor nf recorded d habs hctor hrecord hcheck hl hd values hv u rho rho' hr hw.
  assert(hframed:ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply AcceptedCrestContext.framed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(ids:=ids)(ctor:=ctor)(nf:=nf)(recorded:=recorded)(g:=mkClassGen(ctxNumParams ctx)[] [] [] [] [] LZero []);try eassumption;reflexivity. }
  destruct hd as[[hfields hguards][hn[hout rest]]];cbn[snd]in hn;subst recorded.
  destruct(AbsoluteFieldChecks.constructor ops env1 ctx cs os habs j ctor nf _ _ hctor hrecord)as[fvs[tail[sorts[hlevels[hopen hsorts]]]]].
  rewrite <-hn in hopen,hsorts.
  destruct hr as[x[y[hx[hy[-> ->]]]]].
  eapply RetainedFieldBounds.checked with(ops:=ops)(ctx:=ctx)(prog:=[])(e:=FlatBlockAccessibility.datumCrest d)
    (n:=FlatBlockAccessibility.datumN d)(kinds:=FlatBlockAccessibility.datumKinds d)(nds:=FlatBlockAccessibility.datumNormals d)
    (rest:=FlatBlockAccessibility.datumResult d)(gamma:=ContextOf(ctxParams ctx++holes))(fvs:=fvs)(tail:=tail)(idxArgs:=[])(sorts:=sorts);
    try eassumption.
  - intros dep e nf' hh hf;destruct(whnf_current _ _ _ hh hf)as[hn'[hs hsem]];auto.
  - eapply ParameterHoleContext.satisfied with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
      (isRec:=isRec)(cvs:=cvs);eassumption.
Qed.
End Accepted.
End ParameterCrestConditions.
Print Assumptions ParameterCrestConditions.sized.
