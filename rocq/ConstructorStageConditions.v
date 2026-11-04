(** The actual constructor checks supply uniform scope, grading and
    sizing at each constructor parameter spine, before recursors exist.
    Member annotation contexts and mutual parameter fits are derived from
    the executed former and constructor comparisons. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  FormerCheckFacts SourceClaims SourceFrame SourceVariableBindings ParameterContextBridge
  FlatBlockAccess CtorDataExtraction ConstructorGroupFacts CtorCheckFacts EnvironmentGrowth
  RecordedConstructorChecks AbsoluteFieldChecks AcceptedCrestContext ParameterCrestConditions ConstructorHoleContext.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorStageConditions.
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
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis infer_current:forall d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 phi d e ty.
Hypothesis sort_current:forall d ty s,opEnsureSort ops env1 d ty=ret s->SourceClaims.Red env1 model1 phi d ty(ESort s).
Hypothesis whnf:WhnfTypeReading cval1 env1 phi ops.
Hypothesis whnf_current:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Hypothesis defeq_current:forall d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(sortss:nat->list(list Level))(prop large:bool).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Variable checkedSorts:list(list(list Level)).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Lemma checked:forall m cs j cv nf,nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->
  checkConstantVal ops env1 cv=ret tt /\cv_lparams cv=ctxLps ctx.
Proof.
  intros m cs j cv nf hc hj;destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hc))j cv nf hj)
    as[sorts[hs hrun]].
  split;[exact(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun)))|].
  apply(levels cv nf);apply in_concat;exists cs;split;[eapply nth_error_In;exact hc|eapply nth_error_In;exact hj].
Qed.
Theorem scoped:forall m d,In d(nth m dss[])->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(checked m cs j cv nf hc hj)as[hcheck hl].
  assert(hframed:ParameterContextBridge.FramedType cval1 env1 phi(ContextOf(ctxParams ctx++holes))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { eapply AcceptedCrestContext.framed with(env0:=env0)(model0:=model0)(rawp:=rawp)(isRec:=isRec)(ids:=ids)(ctor:=cv)(nf:=nf)(recorded:=out)(g:=mkClassGen(ctxNumParams ctx)[] [] [] [] [] LZero []);try eassumption;reflexivity. }
  split;[apply SourceFrame.wscoped_range;exact(proj1(proj1 hframed))|exact(proj1(proj2(proj1 hframed)))].
Qed.
Theorem parameters:forall ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->
  forall l cv,nth_error cvs l=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values.
Proof.
  intros ctor nf hc values hv l cv hl;apply in_concat in hc as[cs[hcs hctor]].
  apply In_nth_error in hcs as[m hm];apply In_nth_error in hctor as[j hj].
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m cs hm))j ctor nf hj)
    as[sorts[hs hrun]].
  assert(hm':m<length cvs).
  { assert(hm'':m<length ctors)by(apply nth_error_Some;rewrite hm;discriminate).
    pose proof(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run))as he.
    rewrite he,length_map,length_combine in hm'';lia. }
  eapply ConstructorHoleContext.members_fit with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(holes:=holes)
    (ids:=ids)(m:=m)(former:=nth m cvs InductiveBlocks.defaultCV)(name:=nth m(ctxNames ctx)NAnon)(lps:=ctxLps ctx)
    (ni:=length(ids m))(s:=ctxSort ctx)(prop:=prop)(large:=large)(ctor:=ctor)(nf:=nf)(out:=ctor)(sorts:=sorts);try eassumption.
  apply nth_error_nth';exact hm'.
Qed.
Theorem graded:forall ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->forall u m d,
  In d(nth m dss[])->GradedOn cval1 env1 phi
    (HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids(HM.consList values base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros origin originN horigin values hv u m d hd;pose proof(parameters origin originN horigin values hv)as hparams;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(checked m cs j cv nf hc hj)as[hcheck hl].
  eapply ParameterCrestConditions.graded with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(ctor:=cv)(nf:=nf)(recorded:=out);eassumption.
Qed.
Theorem sized:forall ctor nf,In(ctor,nf)(concat ctors)->forall values,
  HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->forall u m d,
  In d(nth m dss[])->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))
    (HF.accRel C M H cval1 env1 phi(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))u ids(HM.consList values base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros origin originN horigin values hv u m d hd;pose proof(parameters origin originN horigin values hv)as hparams;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct(checked m cs j cv nf hc hj)as[hcheck hl].
  pose proof(AbsoluteFieldChecks.group _ _ _ _ _ abs_run m cs os hc ho)as habs.
  eapply ParameterCrestConditions.sized with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
    (cs:=cs)(os:=os)(j:=j)(ctor:=cv)(nf:=nf)(recorded:=out);eassumption.
Qed.
End Accepted.
End ConstructorStageConditions.
Print Assumptions ConstructorStageConditions.graded.
Print Assumptions ConstructorStageConditions.sized.
