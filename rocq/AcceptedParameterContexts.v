(** Every accepted member has the same satisfied parameter contexts.
    This supplies both directions of the stored LFP presentation clause
    from actual parameter comparisons and checked declared telescopes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  HoleMono SourceClaims FormerCheckFacts BlockHoleFacts FrozenBlockParameters AcceptedParameterFit
  ResolvedBlockValues InductiveValueTransfer EnvironmentGrowth GrowingReading.
From ConLeche Require Import TelescopeContextTransfer AcceptedParameterCoherence AcceptedParameterFit.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedParameterContexts.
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
Theorem contexts:forall j a,nth_error cvs j=Some a->forall l b,nth_error cvs l=Some b->forall rho,
  Sat cval1 env1 phi(rev(FormerCheckFacts.parameters(ctxNumParams ctx)a))rho<->
  Sat cval1 env1 phi(rev(FormerCheckFacts.parameters(ctxNumParams ctx)b))rho.
Proof.
  intros j a ha l b hb rho.
  destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run j a ha)as[ma[sa hma]].
  destruct(FrozenBlockParameters.member_run _ _ _ _ _ _ _ block_run l b hb)as[mb[sb hmb]].
  pose proof(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hma)as hpa.
  pose proof(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ hmb)as hpb.
  rewrite <-num_params in hpa,hpb.
  eapply(TelescopeContextTransfer.equivalent cval1 env1 phi)with(n:=ctxNumParams ctx)(T:=cv_type a)(A:=cv_type b).
  - exact hpa.
  - exact hpb.
  - intro r;destruct(types a(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hma))))r)as[hw ht].
    exact(proj2(GrowingReading.typed _ _ _ _ growth phi _ r hw)).
  - intro r;destruct(types b(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ hmb))))r)as[hw ht].
    exact(proj2(GrowingReading.typed _ _ _ _ growth phi _ r hw)).
  - intros r xs;exact(AcceptedParameterCoherence.fit C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes
      block_run context_run growth defeq types j a ha l b hb r xs).
Qed.
End Coherence.
End AcceptedParameterContexts.
Print Assumptions AcceptedParameterContexts.contexts.
