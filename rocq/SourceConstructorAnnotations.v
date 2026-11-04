(** The exact parameter/member-hole contexts checked for retained crests
    supply the annotation semantics used by source accessibility. Candidate
    family frames satisfy those contexts through the proved hole telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FormerCheckFacts SourceClaims SourceFrame SourceContext SourceVariableBindings
  ParameterContextBridge FlatBlockAccess CtorDataExtraction EnvironmentGrowth AcceptedCrestContext ParameterHoleContext
  ConstructorStageConditions RecordedConstructorChecks SourceFramedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorAnnotations.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono SourceVariableBindings.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)(base:nat->V).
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
Theorem datum:forall ctor nf recorded d,checkConstantVal ops env1 ctor=ret tt->cv_lparams ctor=ctxLps ctx->
  ConstructorDataExtraction.DatumMatches ops env1 ctx holes(ctor,nf)recorded d->forall values,
  (forall m cv,nth_error cvs m=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->forall u,
  SourceFramedReading.On env1 model1 phi(HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
    (HM.consList values base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros ctor nf recorded d hc hl hd values hv u.
  assert(hframed:ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply AcceptedCrestContext.framed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(ids:=ids)(ctor:=ctor)(nf:=nf)(recorded:=recorded)
      (g:=mkClassGen(ctxNumParams ctx)[][][][][]LZero[]);try eassumption;reflexivity. }
  pose proof(ParameterHoleContext.satisfied C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids base
    block_run context_run unique growth01 types index_fields values hv)as hsat.
  apply(SourceFramedReading.of_context env1 model1 phi(ContextOf(ctxParams ctx++holes))_ _ _ hframed).
  intros rho rho'[x[y[hx[hy[-> ->]]]]];split;[exact(hsat u x hx)|exact(hsat u y hy)].
Qed.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis defeq_current:forall dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(sortss:nat->list(list Level))(prop large:bool)(checkedSorts:list(list(list Level))).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Theorem block:forall ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->forall u m d,In d(nth m dss[])->
  SourceFramedReading.On env1 model1 phi(HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
    (HM.consList values base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros origin originN horigin values hv u m d hd.
  assert(hparams:forall l cv,nth_error cvs l=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values).
  { intros l cv hl;eapply ConstructorStageConditions.parameters with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
      (ids:=ids)(ctors:=ctors)(sortss:=sortss)(prop:=prop)(large:=large)(checkedSorts:=checkedSorts)(ctor:=origin)(nf:=originN);eassumption. }
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss prop large ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  exact(datum cv nf out d hcheck hl hdata values hparams u).
Qed.
End Accepted.
End SourceConstructorAnnotations.
Print Assumptions SourceConstructorAnnotations.block.
