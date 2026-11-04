(** Fitting actual generated prefixes supply singleton decoder
    conditions in the frozen former model. Constructor parameter fitting
    and former applications are derived through the accepted comparisons
    and installed assignments; neither is an extra semantic premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FormerCheckFacts BlockHoleFacts CtorReturn FieldInvariants CurriedFormerInstall CurriedConstructorInstall
  AssignedFormerApplications AcceptedPrefixParameters AcceptedMotiveRange FormerReplacementReading
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims SourceDeclaration CtorDataExtraction ConstructorBatchFacts ConstructorGroupFacts
  FrozenBlockParameters InstalledMinorConstructor AcceptedSingletonConditions IndexedSingletonDecode IndexedCtor TupleTower AcceptedPrefixApplications.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedSingletonPrefix.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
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

Variables(ctors:list(list(ConstantVal*nat)))(outs:nat->list(list NestFieldKind*Expr))(sortss:nat->list(list Level))(prop:bool).
Hypothesis ctor_count:length ctors=k.
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop true
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis matches:forall m cs,nth_error ctors m=Some cs->ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.DatumMatches ops env1 ctx holes)cs(outs m)(data m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis counts:forall cs,In cs ctors->length cs<=1.
Hypothesis defeq_current:forall dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis infer_current:forall psi dep e ty,opInfer ops env1 dep e=ret ty->SourceClaims.Full env1 model1 psi dep e ty.
Hypothesis sort_current:forall psi dep ty l,opEnsureSort ops env1 dep ty=ret l->SourceClaims.Red env1 model1 psi dep ty(ESort l).
Hypothesis whnf:WhnfTypeReading cval1 env1 phi ops.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->GradedOn cval1 env1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Theorem conditions:w phi=0->forall values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  IndexedSingletonDecode.Conditions C M H cval1 env1 phi(w phi)k(u phi)
    (MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval1 env1 phi
      (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Proof.
  intros hz values hv.
  assert(hpositions:forall m,m<length ctors->InductiveBlocks.findNameIdx(ctxNames ctx)(nth m(ctxNames ctx)NAnon)=Some m).
  { intros m hm;apply ConstructorBatchFacts.findNameIdx_nth;[exact names_unique|lia]. }
  eapply(AcceptedSingletonConditions.conditions C M H env1 model1 ops ctx phi(u phi)ids base
    (firstn(ctxNumParams ctx)values)data p cvs(Env_find env1)holes env1(fun m=>nth m cvs InductiveBlocks.defaultCV)prop
    ctors sortss outs context_run ctor_count hpositions ctor_runs matches levels counts infer_current sort_current whnf scoped
    (graded values hv)).
  - intros cv nf hin;apply in_concat in hin as[cs[hcs hcv]];apply In_nth_error in hcs as[m hcs];apply In_nth_error in hcv as[j hcv].
    destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ctor_runs m cs hcs))j cv nf hcv)as[us[hus hctor]].
    assert(hnp:ctxNumParams ctx=InductiveBlocks.bs_nP rawp).
    { rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))));
      exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)))). }
    destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
    assert(hm:m<k)by(rewrite <-ctor_count;apply nth_error_Some;rewrite hcs;discriminate).
    assert(hmember:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
    { apply nth_error_nth';rewrite(AcceptedPrefixApplications.member_count env0 env1 ops rawp p isRec cvs ctx holes block_run context_run);exact hm. }
    rewrite <-gen_np at 2;rewrite hnp.
    eapply(FrozenBlockParameters.constructor_parameters C M H env0 env1 env2 model0 model1 cval2 phi ops growth01 growth12 defeq types defeq_current
      (fun cv hc rho=>SourceDeclaration.closed_type_sound env1 model1 ops(fun psi=>infer_current psi 0)(fun psi=>sort_current psi 0)cv hc phi rho)
      rawp isRec cvs p first m(nth m cvs InductiveBlocks.defaultCV)block_run hfirst hmember env1
      (nth m(ctxNames ctx)NAnon)(ctxLps ctx)(length(ids m))(ctxSort ctx)prop true cv nf cv us
      ltac:(rewrite <-hnp;exact hctor)g pre opened).
    + rewrite gen_np;exact hnp.
    + exact prefix_run.
    + rewrite gen_np,gen_params;exact hopen.
    + exact hv.
  - exact(AcceptedPrefixApplications.applications C M H env0 env1 env2 model0 model1 cval2 phi ops rawp p isRec cvs ctx holes
      g pre isorts ids data base block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run resolved declared
      sort_declared indices_declared metadata assignments values hv).
  - rewrite length_firstn,Nat.min_l;[reflexivity|].
    pose proof(ConstructorReturnReading.spineFit_length V ST cval2 env2 phi _ _ _ hv)as hlen;
      rewrite ConstructorFieldInvariants.readFields_length in hlen;rewrite hlen.
    exact(AcceptedPrefixApplications.prefix_length env1 p cvs ctx holes g pre context_run gen_params gen_np prefix_run).
  - exact(index_props values hv).
  - exact hz.
Qed.
End Applications.
End AcceptedSingletonPrefix.
Print Assumptions AcceptedSingletonPrefix.conditions.
