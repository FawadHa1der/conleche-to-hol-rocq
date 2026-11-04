(** Fitting the stored member parameter telescopes supplies the source
    hole context independently of a generated recursor prefix. This is the
    parameter-level interface used to type constructors before recursors
    have been installed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  CtorReturn FormerCheckFacts BlockHoleFacts FormerLookupFacts AcceptedHoleContext InstalledMinorConstructor
  FlatConstructorInstall SourceVariableBindings SourceOpenBindings OpenCanonicalContext MemberHoleContext
  SpecializedTelescopeDomains EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterHoleContext.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceVariableBindings.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Section Accepted.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(model1:EnvModel env1)(phi:Name->nat)(ops:CheckerOps)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ids:nat->list Expr)(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Local Definition member_facts:=AcceptedHoleContext.member_facts C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids
  block_run context_run growth01 types index_fields.
Theorem satisfied:forall values,
  (forall m cv,nth_error cvs m=Some cv->HM.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values)->
  forall u candidate,
  Tuples.InTupleSpace C M(Level_eval phi(ctxSort ctx))(length(ctxNames ctx))
    (HF.indices C M H cval1 env1 phi u ids(HM.consList values base))candidate->
  Sat cval1 env1 phi(ContextOf(ctxParams ctx++holes))
    (HF.frame C M H cval1 env1 phi(length(ctxNames ctx))u ids(HM.consList values base)candidate).
Proof.
  intros values hv u candidate hx.
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
  destruct(member_facts 0 first hfirst)as[hfree[hbound[hstrip[hsort[hlen htype]]]]].
  pose proof(hv 0 first hfirst)as hfit.
  assert(hpslen:length values=ctxNumParams ctx).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval1 env1 phi _ _ _ hfit)as hl;rewrite hlen in hl;exact hl. }
  pose proof(proj1(SourceOpenBindings.closed _ _ _ _ hfree hbound hopen))as hvars.
  pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))as hvarlen.
  assert(hopenfit:HM.SpineFit cval1 env1 phi base(FlatTelescopeAccessibility.readFields 0(map fvarTypeD(ctxParams ctx)))
    values).
  { rewrite(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hopen
      ltac:(split;[pose proof(FlatConstructorInstallation.hasFvar_range _ hfree);lia|exact hbound])_ _ hstrip),
      SpecializedTelescopeDomains.closeFields_no_free.
    - exact hfit.
    - apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hstrip);[pose proof(FlatConstructorInstallation.hasFvar_range _ hfree);lia|lia]. }
  pose proof(proj2(OpenCanonicalContext.parameters cval1 env1 phi _ _ _ _ hfree hbound htype hopen base _ hopenfit))as hsat.
  apply(MemberHoleContext.satisfied C M H cval1 env1 phi ctx holes(Level_eval phi(ctxSort ctx))u ids base
    values hvarlen hvars(proj2(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))hpslen hsat);[|exact hx].
  intros j cv info hj hf.
  pose proof(FormerLookupFacts.member _ _ _ _ _ _ _ _ _ block_run context_run unique j cv info hj hf)as hm.
  destruct(member_facts j cv hm)as[hfree'[hbound'[hstrip'[hsort'[hlen' htype']]]]].
  exists(FormerCheckFacts.parameters(ctxNumParams ctx)cv),(FormerCheckFacts.sort cv);
    split;[exact hstrip'|split;[exact hsort'|split;[exact hfree'|split;[exact hbound'|]]]].
  destruct(htype' base)as[hw ht];split;[exact hw|split;[exact ht|exact(hv j cv hm)]].
Qed.
End Accepted.
End ParameterHoleContext.
Print Assumptions ParameterHoleContext.satisfied.
