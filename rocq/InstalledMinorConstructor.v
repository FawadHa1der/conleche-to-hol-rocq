(** The constructor application in an actual generated minor denotes its
    original-model injection. Parameter fit comes from executed former and
    constructor comparisons, while name/value facts are the precise outputs
    of ConstructorBatchInstallation. No checker run is replayed after growth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono
  HoleMono FlatTeleAcc FlatBlockAccess IndexedCtor CurriedConstructorInstall
  ClassCtorFacts ClassOwnMetadata BlockHoleFacts BlockParameterValues FormerCheckFacts
  MinorDeclarationSupport PrefixParameterValues GeneratedMajorReading
  SourceClaims DeclaredValueLevels EnvironmentGrowth FrozenBlockParameters FrozenConstructorApplications.
Import ListNotations.
Unset Implicit Arguments.
Module InstalledMinorConstructor.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Lemma first_opened:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  exists first opened,nth_error cvs 0=Some first /\
    openPisAtFvars(ctxNumParams ctx)(cv_type first)0=Some(ctxParams ctx,opened).
Proof.
  intros p cvs find ctx holes hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hcv hr]];apply bind_ok in hr as[[ps tail][hp hr]];
    apply bind_ok in hr as[hs[hh hr]];inversion hr;subst ctx.
  apply unwrap_ok in hcv,hp;exists cv,tail;split;[destruct cvs;exact hcv|exact hp].
Qed.
Lemma ctor_value:forall ops env p tys rd ms c ca x,classCtorOf ops env p tys rd ms c ca=ret x->ctorVal x=fst ca.
Proof.
  intros ops env p tys rd ms c ca x hr.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hr)as[e0[pos[ihs[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[_[_[_[_[_[_[_ ->]]]]]]];reflexivity.
Qed.
Section Application.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq0:forall d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types0:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis defeq1:forall d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types1:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Variables(rawp:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(p:InductiveBlocks.BlockShape)
  (ctx:NestCtx)(find:Name->option ConstantInfo)(holes:list Expr)
  (isorts:nat->Level)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Variables(m j:nat)(d:FlatBlockAccessibility.CtorDatum)(former ctor:ConstantVal)(nf:nat).
Hypothesis former_member:nth_error cvs m=Some former.
Hypothesis member:m<length(ctxNames ctx).
Hypothesis datum:nth_error(data m)j=Some d.
Variables(sourceenv:Env)(name:Name)(ni:nat)(sort:Level)(prop large:bool)(out:ConstantVal)(sorts:list Level).
Hypothesis constructor_run:checkSumCtor ops sourceenv env1 name(ctxLps ctx)(ctxNumParams ctx)ni sort prop large ctor nf former=ret(out,sorts).
Hypothesis declared:DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(FormerCheckFacts.parameters(ctxNumParams ctx)ctor).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<length(ctxNames ctx)->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis found:Env_find env2(cv_name ctor)=Some(CICtor ctor(ctxNumParams ctx)nf).
Hypothesis levels:cv_lparams ctor=ctxLps ctx.
Hypothesis assigned:forall psi,cval2(cv_name ctor)psi=CurriedConstructorInstallation.curried C M H cval1 env1 psi ctx
  (Level_eval psi(ctxSort ctx))(fun q=>Level_eval psi(isorts q))ids data base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m j.
Variables(g:ClassGen)(rd:ClassRead)(ms:list TargetMajor)(ctors:list(list(ConstantVal*nat)))
  (classenv:Env)(tys:list Expr)(c:nat)(x:ClassCtor).
Hypothesis class_run:classCtorOf ops classenv p tys rd ms c(ctor,nf)=ret x.
Hypothesis own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Hypothesis own_member:majorMember(nth c ms defaultMajor)=Some m.
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Theorem application:forall pre values dep,
  prefixBinders g=Some pre->genNumParams g<=dep->dep<=length values->
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall xs,HoleMonotonicity.SpineFit cval1 env1 phi
    (CurriedConstructorInstallation.frameAt C M H cval1 env1 phi ctx(Level_eval phi(ctxSort ctx))
      (fun q=>Level_eval phi(isorts q))ids data(HoleMonotonicity.consList(firstn(genNumParams g)values)base))
    (FlatBlockAccessibility.normalFields ctx d)xs->
  let target:=HoleMonotonicity.consList(firstn dep values)base in
  SpineModel.apps(interp cval2 env2 phi target(EConst(cv_name(ctorVal x))(majorLevels(nth c(genClasses g)defaultMajor))))
    (GeneratedMajorReading.parameterValues C M H cval2 env2 phi g c dep target++xs)=
    IndexedConstructors.injection C M(Level_eval phi(ctxSort ctx))j xs.
Proof.
  intros pre values dep hpre hnp hdep hfit xs hxs;cbn zeta.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[hnames[hlps[hnparam[hlen hholes]]]].
  pose proof(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run))))as hnraw.
  assert(hc:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in own_member by assumption;discriminate]. }
  assert(hlevels:majorLevels(nth c ms defaultMajor)=map LParam(ctxLps ctx)).
  { rewrite Forall_forall in own;specialize(own _ (nth_In ms defaultMajor hc)m own_member).
    destruct own as[_[hl _]];rewrite hl,hlps;reflexivity. }
  assert(hparams:GeneratedMajorReading.parameterValues C M H cval2 env2 phi g c dep
    (HoleMonotonicity.consList(firstn dep values)base)=firstn(genNumParams g)values).
  { apply(PrefixParameterValues.parameters C M H cval2 env2 phi g c dep).
    - rewrite gen_params,gen_np;exact hlen.
    - rewrite gen_classes,gen_params;exact(MinorDeclarationSupport.own_arguments _ _ _ _ _ context_run ctors ms c m own own_member).
    - rewrite gen_params;exact(BlockParameterValues.blockNestCtx_params _ _ _ _ _ context_run).
    - exact hnp.
    - exact hdep. }
  rewrite hparams,gen_classes,hlevels,(ctor_value _ _ _ _ _ _ _ _ _ class_run);cbn[fst].
  apply(FrozenConstructorApplications.applications C M H cval1 cval2 env1 env2 ctx isorts ids data base
    (FormerCheckFacts.parameters(ctxNumParams ctx)ctor)m j(cv_name ctor)(CICtor ctor(ctxNumParams ctx)nf)
    member ltac:(apply nth_error_Some;rewrite datum;discriminate)(em_cval_congr model1)
    declared sort_declared indices_declared found levels assigned phi _ _ d xs datum).
  - destruct(first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
    rewrite hnparam,hnraw.
    eapply(FrozenBlockParameters.constructor_parameters C M H env0 env1 env2 model0 model1 cval2 phi ops
      growth01 growth12 defeq0 types0 defeq1 types1 rawp isRec cvs p first m former block_run hfirst former_member
      sourceenv name(ctxLps ctx)ni sort prop large ctor nf out sorts ltac:(rewrite <-hnraw,<-hnparam;exact constructor_run) g pre opened).
    + rewrite gen_np,hnparam;exact hnraw.
    + exact hpre.
    + rewrite gen_np,gen_params;exact hopen.
    + exact hfit.
  - exact hxs.
Qed.
End Application.
End InstalledMinorConstructor.
Print Assumptions InstalledMinorConstructor.application.
