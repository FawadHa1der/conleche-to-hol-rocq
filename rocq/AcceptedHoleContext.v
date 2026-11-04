(** Successful former validation and the actual generated prefix
    supply the source context of every candidate family. All temporary
    member annotations, parameter fits, universe agreement and declaration
    readings are obtained from the executed runs and model growth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  CtorReturn FormerCheckFacts BlockHoleFacts FormerLookupFacts AcceptedParameterFit AcceptedPrefixParameters
  InstalledMinorConstructor FlatConstructorInstall SourceClaims SourceDeclaration SourceConstants SourceVariableBindings
  SourceOpenBindings OpenCanonicalContext MemberHoleContext SpecializedTelescopeDomains
  EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedHoleContext.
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
Lemma num_params:ctxNumParams ctx=InductiveBlocks.bs_nP rawp.
Proof.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));
    exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))).
Qed.
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Proof.
  pose proof context_run as hc;unfold blockNestCtx in hc;apply bind_ok in hc as[cv[hcv hc]];
    apply bind_ok in hc as[[ps tail][hp hc]];apply bind_ok in hc as[hs[hh hc]];inversion hc;reflexivity.
Qed.
Lemma member_facts:forall m cv,nth_error cvs m=Some cv->
  hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0 /\
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(FormerCheckFacts.parameters(ctxNumParams ctx)cv,
    InductiveBlocks.mkPis(ids m)(ESort(FormerCheckFacts.sort cv))) /\
  Level_eval phi(FormerCheckFacts.sort cv)=Level_eval phi(ctxSort ctx) /\
  length(FormerCheckFacts.parameters(ctxNumParams ctx)cv)=ctxNumParams ctx /\
  forall rho,WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Proof.
  intros m cv hm;destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))m cv hm)
    as[ms[hms[ht hs]]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht))))as hc.
  destruct(SourceDeclaration.checked_scope _ _ _ hc)as[hl[hfree hbound]].
  split;[exact hfree|split;[exact hbound|split]].
  - rewrite(index_fields m cv hm),num_params;exact(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ ht).
  - split;[rewrite context_sort;exact(hs phi)|split].
    + rewrite num_params;exact(proj1(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ ht)).
    + intro rho;destruct(types cv hc rho)as[hw hty];destruct(GrowingReading.typed _ _ _ _ growth01 phi _ rho hw)as[he hw'];split;[exact hw'|rewrite he;exact hty].
Qed.
Lemma parameters_fit:forall values,HM.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m cv,nth_error cvs m=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)
    (firstn(ctxNumParams ctx)values).
Proof.
  intros values hv m cv hm.
  pose proof(AcceptedPrefixParameters.parameters C M H env0 env1 env2 model0 model1 cval2 phi ops growth01 growth12
    rawp p isRec cvs ctx(Env_find env1)holes block_run context_run defeq types g pre gen_np gen_params prefix_run m cv hm base values hv)as hh;rewrite gen_np in hh;exact hh.
Qed.
Theorem satisfied:forall values,HM.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->forall u candidate,
  Tuples.InTupleSpace C M(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))
    (HF.indices C M H cval1 env1 phi u ids(HM.consList(firstn(ctxNumParams ctx)values)base))candidate->
  Sat cval1 env1 phi(ContextOf(ctxParams ctx++holes))
    (HF.frame C M H cval1 env1 phi(length(ctxNames ctx))u ids(HM.consList(firstn(ctxNumParams ctx)values)base)candidate).
Proof.
  intros values hv u candidate hx.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
  destruct(member_facts 0 first hfirst)as[hfree[hbound[hstrip[hsort[hlen htype]]]]].
  pose proof(parameters_fit values hv 0 first hfirst)as hfit.
  assert(hpslen:length(firstn(ctxNumParams ctx)values)=ctxNumParams ctx).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi _ _ _ hfit)as hl;rewrite hlen in hl;exact hl. }
  pose proof(proj1(SourceOpenBindings.closed _ _ _ _ hfree hbound hopen))as hvars.
  pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))as hvarlen.
  assert(hopenfit:HM.SpineFit cval1 env1 phi base(FlatTelescopeAccessibility.readFields 0(map fvarTypeD(ctxParams ctx)))
    (firstn(ctxNumParams ctx)values)).
  { rewrite(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hopen
      ltac:(split;[pose proof(FlatConstructorInstallation.hasFvar_range _ hfree);lia|exact hbound])_ _ hstrip),
      SpecializedTelescopeDomains.closeFields_no_free.
    - exact hfit.
    - apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hstrip);[pose proof(FlatConstructorInstallation.hasFvar_range _ hfree);lia|lia]. }
  pose proof(proj2(OpenCanonicalContext.parameters cval1 env1 phi _ _ _ _ hfree hbound htype hopen base _ hopenfit))as hsat.
  apply(MemberHoleContext.satisfied C M H cval1 env1 phi ctx holes(Level_eval phi(ctxSort ctx))u ids base
    (firstn(ctxNumParams ctx)values)hvarlen hvars(proj2(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))hpslen hsat);[|exact hx].
  intros j cv info hj hf.
  pose proof(FormerLookupFacts.member _ _ _ _ _ _ _ _ _ block_run context_run unique j cv info hj hf)as hm.
  destruct(member_facts j cv hm)as[hfree'[hbound'[hstrip'[hsort'[hlen' htype']]]]].
  exists(FormerCheckFacts.parameters(ctxNumParams ctx)cv),(FormerCheckFacts.sort cv);
    split;[exact hstrip'|split;[exact hsort'|split;[exact hfree'|split;[exact hbound'|]]]].
  destruct(htype' base)as[hw ht];split;[exact hw|split;[exact ht|exact(parameters_fit values hv j cv hm)]].
Qed.
End Accepted.
End AcceptedHoleContext.
Print Assumptions AcceptedHoleContext.satisfied.
