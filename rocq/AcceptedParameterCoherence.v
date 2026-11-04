(** Any stored member's fitting parameter spine fits every other
    accepted member. The actual parameter comparisons run in the original
    environment; only their proved readings are transported to the former
    environment. No operational monotonicity is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  HoleMono SourceClaims FormerCheckFacts BlockHoleFacts FrozenBlockParameters AcceptedParameterFit
  ResolvedBlockValues InductiveValueTransfer EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedParameterCoherence.
Import BlockInstallation BlockPositivity.
Section Coherence.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis defeq:forall d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Lemma num_params:ctxNumParams ctx=InductiveBlocks.bs_nP rawp.
Proof.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));
    exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))).
Qed.
Lemma frozen:forall j cv,nth_error cvs j=Some cv->forall rho xs,
  HoleMonotonicity.SpineFit cval0 env0 phi rho(FormerCheckFacts.parameters(ctxNumParams ctx)cv)xs<->
  HoleMonotonicity.SpineFit cval1 env1 phi rho(FormerCheckFacts.parameters(ctxNumParams ctx)cv)xs.
Proof.
  intros j cv hj rho xs;destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run j cv hj)as[ms[s hr]].
  rewrite num_params;apply(InductiveValueTransfer.spineFit_transfer C M H cval0 cval1 env0 env1 phi phi _
    (ResolvedBlockValues.fields_read C M H cval0 cval1 env0 env1(GrowingReading.lookup _ _ _ _ growth)
      (GrowingReading.values _ _ _ _ growth)phi _(FrozenBlockParameters.parameter_resolves _ _ _ _ _ _ hr))xs rho rho);intro;reflexivity.
Qed.
Theorem fit:forall j a,nth_error cvs j=Some a->forall l b,nth_error cvs l=Some b->forall rho xs,
  HoleMonotonicity.SpineFit cval1 env1 phi rho(FormerCheckFacts.parameters(ctxNumParams ctx)a)xs<->
  HoleMonotonicity.SpineFit cval1 env1 phi rho(FormerCheckFacts.parameters(ctxNumParams ctx)b)xs.
Proof.
  intros j a ha l b hb rho xs;rewrite <-(frozen j a ha rho xs),<-(frozen l b hb rho xs),num_params.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ block_run)as[ms[members[first[s[qs[h1[h2[h3[h4[hcs hrest]]]]]]]]]].
  assert(hfirst:nth_error cvs 0=Some first)by(rewrite hcs;reflexivity).
  rewrite(AcceptedParameterFit.block env0 model0 phi ops defeq types rawp isRec env1 cvs p first block_run hfirst j a ha rho xs),
    (AcceptedParameterFit.block env0 model0 phi ops defeq types rawp isRec env1 cvs p first block_run hfirst l b hb rho xs);reflexivity.
Qed.
End Coherence.
End AcceptedParameterCoherence.
Print Assumptions AcceptedParameterCoherence.fit.
