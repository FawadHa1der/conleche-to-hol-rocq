(** Accepted shared-parameter comparison supplies all member-hole
    applications in every fitting generated prefix. Former applications
    are read from installed assignments, rather than assumed independently. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FormerCheckFacts BlockHoleFacts CtorReturn FieldInvariants CurriedFormerInstall CurriedConstructorInstall
  AssignedFormerApplications AcceptedPrefixParameters AcceptedMotiveRange FormerReplacementReading
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedPrefixApplications.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Section Applications.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(pds m)m.
Lemma member_count:length cvs=k.
Proof.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[he rest]].
  pose proof(f_equal(@length Name)hn)as hl;rewrite length_map in hl.
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames in *;rewrite he;exact hl.
Qed.
Lemma prefix_length:ctxNumParams ctx<=length pre.
Proof.
  pose proof prefix_run as hp;unfold prefixBinders in hp;destruct(optionMapM _ _)as[bs|];try discriminate;
    inversion hp;subst pre;rewrite length_app,length_map,gen_params.
  pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))));lia.
Qed.
Theorem applications:forall values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  FormerReplacementReading.FormerApplications cval1 env1 phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
      (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)).
Proof.
  intros values hv;apply(AssignedFormerApplications.applications C M H cval0 cval1 env0 env1 ctx isorts ids data base pds
    (em_cval_congr model0)growth01 resolved declared sort_declared indices_declared metadata assignments
    p cvs(Env_find env1)holes context_run phi(firstn(ctxNumParams ctx)values)).
  - rewrite length_firstn,Nat.min_l;[reflexivity|].
    pose proof(ConstructorReturnReading.spineFit_length V ST cval2 env2 phi _ _ _ hv)as hlen;
      rewrite ConstructorFieldInvariants.readFields_length in hlen;rewrite hlen;exact prefix_length.
  - intros m hm;assert(hm':m<length cvs)by(rewrite member_count;exact hm).
    pose proof(nth_error_nth' cvs InductiveBlocks.defaultCV hm')as hcv.
    pose proof(AcceptedPrefixParameters.parameters C M H env0 env1 env2 model0 model1 cval2 phi ops growth01 growth12
      rawp p isRec cvs ctx(Env_find env1)holes block_run context_run defeq types
      g pre gen_np gen_params prefix_run m _ hcv base values hv)as hr.
    rewrite gen_np in hr;exact hr.
Qed.
End Applications.
End AcceptedPrefixApplications.
Print Assumptions AcceptedPrefixApplications.applications.
