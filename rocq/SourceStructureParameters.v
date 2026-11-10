(** The parameter fit recovered from an installed structure former also
    fits its checked constructor. The direction is the actual constructor
    parameter comparison, without injectivity of semantic Pi types. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity HoleMono FormerCheckFacts ConstructorGroupFacts
  SourceClaims SourceDeclaration AcceptedParameterFit BlockHoleFacts ConstructorParameterFit EnvironmentGrowth GrowingReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStructureParameters.
Import BlockInstallation BlockPositivity.
Section Parameters.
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
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis defeq_current:forall d a b,opDefEq ops env1 d a b=ret true->SourceClaims.DefEq env1 model1 phi d a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\IsTy(interp cval1 env1 phi rho(cv_type cv)).
Theorem constructor_fit:forall m former,nth_error cvs m=Some former->forall name lps ni s prop large ctor nf out sorts,
  checkSumCtor ops env1 env1 name lps(ctxNumParams ctx)ni s prop large ctor nf former=ret(out,sorts)->forall base values,
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)former)values->
  HoleMonotonicity.SpineFit cval1 env1 phi base(FormerCheckFacts.parameters(ctxNumParams ctx)ctor)values.
Proof.
  intros m former hm name lps ni s prop large ctor nf out sorts hc base values hv.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[hms[hnp hitems]]].
  destruct(hitems m former hm)as[ms[hms'[htele hs]]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ htele))))as hchecked.
  destruct(SourceDeclaration.checked_scope _ _ _ hchecked)as[hu[hfree hbound]].
  assert(hnp':ctxNumParams ctx=InductiveBlocks.bs_nP rawp).
  { rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));exact hnp. }
  pose proof(AcceptedParameterFit.stored_parameters _ _ _ _ _ _ htele)as hp;rewrite <-hnp' in hp.
  assert(htype:forall rho,WellDenoted cval1 env1 phi rho(cv_type former) /\IsTy(interp cval1 env1 phi rho(cv_type former))).
  { intro rho;destruct(types former hchecked rho)as[hw ht];destruct(GrowingReading.typed _ _ _ _ growth phi _ rho hw)as[he hw'];
      split;[exact hw'|rewrite he;exact ht]. }
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)as hctor.
  exact(proj2(ConstructorParameterFit.constructor_fit env1 model1 phi ops defeq_current types_current env1 name lps
    (ctxNumParams ctx)ni s prop large ctor nf former out sorts _ _ _ _ hc hfree hbound htype hp hctor base values)hv).
Qed.
End Parameters.
End SourceStructureParameters.
Print Assumptions SourceStructureParameters.constructor_fit.
