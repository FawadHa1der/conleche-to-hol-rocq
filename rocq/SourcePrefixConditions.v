(** Every fitted generated recursor prefix supplies the original source
    parameter context. The actual constructor and absolute-field checks then
    derive annotation semantics and universe bounds uniformly for its LFP
    graph; no grading or field-bound conclusion is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FormerCheckFacts SourceClaims SourceFrame SourceContext SourceVariableBindings
  ParameterContextBridge FlatBlockAccess CtorDataExtraction EnvironmentGrowth AcceptedCrestContext ParameterHoleContext
  ConstructorStageConditions RecordedConstructorChecks SourceFramedReading SourceRetainedBounds AbsoluteFieldChecks RetainedFieldBounds SourceConstructorAnnotations SourceConstructorSizing AcceptedPrefixParameters.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePrefixConditions.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono SourceVariableBindings.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)(phi:Name->nat)(ops:CheckerOps)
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
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(sortss:nat->list(list Level))(prop large:bool)(checkedSorts:list(list(list Level))).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Variables(g:ClassGen)(pre:list Expr).
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Lemma parameters:forall values,HM.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m cv,nth_error cvs m=Some cv->HM.SpineFit cval1 env1 phi base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)(firstn(ctxNumParams ctx)values).
Proof.
  intros values hv m cv hc.
  pose proof(AcceptedPrefixParameters.parameters C M H env0 env1 env2 model0 model1 cval2 phi ops growth01 growth12
    rawp p isRec cvs ctx(Env_find env1)holes block_run context_run defeq types g pre gen_np gen_params prefix_run
    m cv hc base values hv)as hh;rewrite gen_np in hh;exact hh.
Qed.
Theorem annotated:forall values,HM.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall u m d,In d(nth m dss[])->SourceFramedReading.On env1 model1 phi
    (HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
      (HM.consList(firstn(ctxNumParams ctx)values)base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros values hv u m d hd.
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss prop large ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  eapply SourceConstructorAnnotations.datum with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(holes:=holes)(ctor:=cv)(nf:=nf)(recorded:=out);try eassumption.
  exact(parameters values hv).
Qed.
Theorem sized:forall values,HM.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall u m d,In d(nth m dss[])->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))
    (HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids
      (HM.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros values hv u m d hd.
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids ctors sortss prop large ctor_runs levels m cs j cv nf hc hj)as[hcheck hl].
  pose proof(AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)as habs.
  eapply SourceConstructorSizing.datum_sized with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(holes:=holes)(ctor:=cv)(nf:=nf)(recorded:=out)(cs:=cs)(os:=os)(j:=j);try eassumption.
  exact(parameters values hv).
Qed.
End Accepted.
End SourcePrefixConditions.
Print Assumptions SourcePrefixConditions.annotated.
Print Assumptions SourcePrefixConditions.sized.
