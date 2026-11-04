(** An actual checked constructor's parameter spine satisfies every
    source member-hole annotation. Constructor/former comparison is proved
    in the former environment; mutual-former comparison is transported from
    the original environment without replaying checker operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  HoleMono HoleFrame SourceClaims SourceVariableBindings FormerCheckFacts ConstructorGroupFacts
  AcceptedHoleContext AcceptedParameterCoherence ConstructorParameterFit ParameterHoleContext EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorHoleContext.
Import BlockInstallation BlockPositivity.
Section Contexts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis defeq:forall d a b,opDefEq ops env0 d a b=ret true->SourceClaims.DefEq env0 model0 phi d a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis defeq_current:forall d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Theorem members_fit:forall m former,nth_error cvs m=Some former->forall name lps ni s prop large ctor nf out sorts,
  checkSumCtor ops env1 env1 name lps(ctxNumParams ctx)ni s prop large ctor nf former=ret(out,sorts)->forall base values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->
  forall l cv,nth_error cvs l=Some cv->
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values.
Proof.
  intros m former hm name lps ni s prop large ctor nf out sorts hc base values hv l cv hl.
  destruct(AcceptedHoleContext.member_facts C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth types index_fields m former hm)as[hfree[hbound[hp[hs[hn htype]]]]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as hctor.
  pose proof(proj1(ConstructorParameterFit.constructor_fit env1 model1 phi ops defeq_current types_current env1 name lps
    (ctxNumParams ctx)ni s prop large ctor nf former out sorts _ _ _ _ hc hfree hbound htype hp hctor base values)hv)as hf.
  exact(proj1(AcceptedParameterCoherence.fit C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes
    block_run context_run growth defeq types m former hm l cv hl base values)hf).
Qed.
Theorem satisfied:forall m former,nth_error cvs m=Some former->forall name lps ni s prop large ctor nf out sorts,
  checkSumCtor ops env1 env1 name lps(ctxNumParams ctx)ni s prop large ctor nf former=ret(out,sorts)->forall base values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values->forall u candidate,
  Tuples.InTupleSpace C M(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))
    (MemberHoleFrames.indices C M H cval1 env1 phi u ids(HoleMonotonicity.consList values base))candidate->
  Sat cval1 env1 phi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))
    (MemberHoleFrames.frame C M H cval1 env1 phi(length(ctxNames ctx))u ids(HoleMonotonicity.consList values base)candidate).
Proof.
  intros m former hm name lps ni s prop large ctor nf out sorts hc base values hv u candidate hx.
  apply(ParameterHoleContext.satisfied C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids base
    block_run context_run unique growth types index_fields values);[|exact hx].
  exact(members_fit m former hm name lps ni s prop large ctor nf out sorts hc base values hv).
Qed.
End Contexts.
End ConstructorHoleContext.
Print Assumptions ConstructorHoleContext.satisfied.
