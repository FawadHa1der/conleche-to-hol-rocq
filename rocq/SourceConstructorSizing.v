(** The exact parameter/member-hole contexts checked for retained crests
    supply the annotation semantics used by source accessibility. Candidate
    family frames satisfy those contexts through the proved hole telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FormerCheckFacts SourceClaims SourceFrame SourceContext SourceVariableBindings
  ParameterContextBridge FlatBlockAccess CtorDataExtraction EnvironmentGrowth AcceptedCrestContext ParameterHoleContext
  ConstructorStageConditions RecordedConstructorChecks SourceFramedReading SourceRetainedBounds AbsoluteFieldChecks RetainedFieldBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorSizing.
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
Hypothesis normal:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Theorem datum_sized:forall cs os j ctor nf recorded d,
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
  eapply SourceRetainedBounds.checked with(ops:=ops)(ctx:=ctx)(prog:=[])(e:=FlatBlockAccessibility.datumCrest d)
    (n:=FlatBlockAccessibility.datumN d)(kinds:=FlatBlockAccessibility.datumKinds d)(nds:=FlatBlockAccessibility.datumNormals d)
    (rest:=FlatBlockAccessibility.datumResult d)(gamma:=ContextOf(ctxParams ctx++holes))(fvs:=fvs)(tail:=tail)(idxArgs:=[])(sorts:=sorts);
    try eassumption.

  - eapply ParameterHoleContext.satisfied with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
      (isRec:=isRec)(cvs:=cvs);eassumption.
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
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Theorem sized:forall ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->forall u m d,
  In d(nth m dss[])->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))
    (HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids(HM.consList values base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros origin originN horigin values hv u m d hd;assert(hparams:forall l cv,nth_error cvs l=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values).
  { intros l cv hl;eapply ConstructorStageConditions.parameters with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
      (ids:=ids)(ctors:=ctors)(sortss:=sortss)(prop:=prop)(large:=large)(checkedSorts:=checkedSorts)(ctor:=origin)(nf:=originN);eassumption. }
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss prop large ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  pose proof(AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)as habs.
  eapply datum_sized with(cs:=cs)(os:=os)(j:=j)(ctor:=cv)(nf:=nf)(recorded:=out);eassumption.
Qed.
End Accepted.
End SourceConstructorSizing.
Print Assumptions SourceConstructorSizing.sized.
