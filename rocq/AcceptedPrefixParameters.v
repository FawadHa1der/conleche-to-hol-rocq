(** Actual former validation supplies the frozen parameter/index domain
    readings and parameter fit needed by generated motives and recursors.
    The block context uses the refined output shape of checkBlockInds. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono FlatTeleAcc
  FormerCheckFacts AcceptedParameterFit FlatConstructorInstall PrefixParameterValues
  FrozenBlockParameters InstalledMinorConstructor BlockHoleFacts ResolvedBlockValues
  ReadNameSupport ResolvedReading InductiveValueTransfer EnvironmentGrowth GrowingReading SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedPrefixParameters.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Lemma indices_resolve:forall ops env np ms cv sort,checkBlockTele ops env np ms=ret(cv,sort)->
  ResolvedBlockValues.FieldsResolve env(FormerCheckFacts.indices np cv).
Proof.
  intros ops env np ms cv sort hc.
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hc))))as hcheck.
  destruct(checkConstantVal_inv _ _ _ hcheck)as[_[_[_[_[_[_[hr _]]]]]]].
  pose proof(proj2(FrozenBlockParameters.strip_resolves _ _ _ _ (AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hc)env hr))as hbody.
  exact(proj1(FrozenBlockParameters.strip_resolves _ _ _ _
    (AcceptedParameterFit.strip_mkPis(FormerCheckFacts.indices np cv)(ESort sort))env hbody)).
Qed.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Variables(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(find:Name->option ConstantInfo)(holes:list Expr).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Lemma num_params:ctxNumParams ctx=InductiveBlocks.bs_nP rawp.
Proof.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
  exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))).
Qed.
Lemma resolved_grow:forall fs,ResolvedBlockValues.FieldsResolve env0 fs->ResolvedBlockValues.FieldsResolve env1 fs.
Proof.
  intros fs hf e he;apply(ReadNameSupport.extends env0 env1(GrowingReading.lookup _ _ _ _ growth01));exact(hf e he).
Qed.
Theorem domains:forall m cv,nth_error cvs m=Some cv->
  InductiveValueTransfer.FieldsEq C M H cval1 cval2 env1 env2 phi phi(FormerCheckFacts.parameters(ctxNumParams ctx)cv) /\
  InductiveValueTransfer.FieldsEq C M H cval1 cval2 env1 env2 phi phi(FormerCheckFacts.indices(ctxNumParams ctx)cv).
Proof.
  intros m cv hm;destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run m cv hm)as[ms[sort hr]].
  rewrite num_params;split;apply(ResolvedBlockValues.fields_read C M H cval1 cval2 env1 env2
    (GrowingReading.lookup _ _ _ _ growth12)(GrowingReading.values _ _ _ _ growth12));apply resolved_grow.
  - exact(FrozenBlockParameters.parameter_resolves _ _ _ _ _ _ hr).
  - exact(indices_resolve _ _ _ _ _ _ hr).
Qed.
Hypothesis defeq:forall d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Theorem parameters:forall g pre,genNumParams g=ctxNumParams ctx->genParams g=ctxParams ctx->prefixBinders g=Some pre->
  forall m cv,nth_error cvs m=Some cv->forall base values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)(firstn(genNumParams g)values).
Proof.
  intros g pre hnp hparams hpre m cv hm base values hv.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
  destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run 0 first hfirst)as[ms[sort hr]].
  destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run m cv hm)as[ms'[sort' hr']].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hr))))as hcheck.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ hcheck)as[hfree hbound].
  assert(hfirstFit:HoleMonotonicity.SpineFit cval2 env2 phi base(FormerCheckFacts.parameters(InductiveBlocks.bs_nP rawp)first)(firstn(genNumParams g)values)).
  { apply(PrefixParameterValues.parameters_fit C M H cval2 env2 phi g pre(cv_type first)
      (FormerCheckFacts.parameters(InductiveBlocks.bs_nP rawp)first)
      (InductiveBlocks.mkPis(FormerCheckFacts.indices(InductiveBlocks.bs_nP rawp)first)(ESort sort))opened hpre ltac:(split;lia)).
    - rewrite hnp,hparams;exact hopen.
    - rewrite hnp,num_params;exact(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hr).
    - exact hv. }
  pose proof(EnvironmentGrowth.grows_trans growth01 growth12)as growth02.
  assert(hold:HoleMonotonicity.SpineFit cval0 env0 phi base(FormerCheckFacts.parameters(InductiveBlocks.bs_nP rawp)first)(firstn(genNumParams g)values)).
  { apply(InductiveValueTransfer.spineFit_transfer C M H cval0 cval2 env0 env2 phi phi _
      (ResolvedBlockValues.fields_read C M H cval0 cval2 env0 env2(GrowingReading.lookup _ _ _ _ growth02)
        (GrowingReading.values _ _ _ _ growth02)phi _(FrozenBlockParameters.parameter_resolves _ _ _ _ _ _ hr))
      _ base base(fun _=>eq_refl));exact hfirstFit. }
  pose proof(proj2(AcceptedParameterFit.block env0 model0 phi ops defeq types rawp isRec env1 cvs p first block_run hfirst m cv hm
    base(firstn(genNumParams g)values))hold)as hcv.
  rewrite num_params;apply(InductiveValueTransfer.spineFit_transfer C M H cval0 cval1 env0 env1 phi phi _
    (ResolvedBlockValues.fields_read C M H cval0 cval1 env0 env1(GrowingReading.lookup _ _ _ _ growth01)
      (GrowingReading.values _ _ _ _ growth01)phi _(FrozenBlockParameters.parameter_resolves _ _ _ _ _ _ hr'))
    _ base base(fun _=>eq_refl));exact hcv.
Qed.
End Parameters.
End AcceptedPrefixParameters.
Print Assumptions AcceptedPrefixParameters.parameters.
Print Assumptions AcceptedPrefixParameters.domains.
