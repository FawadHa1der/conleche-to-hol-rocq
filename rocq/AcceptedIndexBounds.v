(** Accepted source former and index checks determine the index universe
    and its whole dependent telescope bound. The model's stored declaration
    law supplies all restricted valuations; no index proposition or sizing
    certificate is supplied by the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc TupleTower SourceClaims SourceDeclaration SourceLevelSupport
  FormerCheckFacts FormerLookupFacts BlockHoleFacts AcceptedHoleContext AcceptedMotiveRange EnvironmentGrowth
  CheckedIndexSorts IndexOpening CheckedIndexBounds RestrictedIndexBounds.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedIndexBounds.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Definition level(ctx:NestCtx)(rows:list(list Level))m:=CheckedIndexSorts.restricted(ctxLps ctx)(nth m rows []).
Lemma level_defined:forall ctx rows m,Level_allParamsDefined(ctxLps ctx)(level ctx rows m)=true.
Proof. intros;apply CheckedIndexSorts.restricted_defined. Qed.
Lemma combine_nth:forall A B(xs:list A)(ys:list B)i x y,
  nth_error xs i=Some x->nth_error ys i=Some y->nth_error(combine xs ys)i=Some(x,y).
Proof. intros A B xs;induction xs;intros[|b ys][|i]x y hx hy;try discriminate;[inversion hx;inversion hy;reflexivity|apply IHxs;assumption]. Qed.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(ids:nat->list Expr)(base:nat->V)(rows:list(list Level)).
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
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis infer:forall psi d e ty,opInfer ops env1 d e=ret ty->SourceClaims.Full env1 model1 psi d e ty.
Hypothesis sort:forall psi d ty u,opEnsureSort ops env1 d ty=ret u->SourceClaims.Red env1 model1 psi d ty(ESort u).
Hypothesis index_run:checkBlockIdxSorts ops env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret rows.
Theorem bounded:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<length(ctxNames ctx)->TupleTowers.BoundS C M(Level_eval phi(level ctx rows m))
    (TupleTowers.teleOfFields C M H cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Proof.
  intros values hv m hm.
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)as hnames.
  assert(hm':m<length cvs)by(rewrite <-hnames,length_map in hm;exact hm).
  set(cv:=nth m cvs InductiveBlocks.defaultCV).
  assert(hcv:nth_error cvs m=Some cv)by(apply nth_error_nth';exact hm').
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[hmembers[hnp hitems]]].
  destruct(hitems m cv hcv)as[ms[hms[htele hsort]]].
  assert(hpair:nth_error(combine(InductiveBlocks.bs_members p)cvs)m=Some(ms,cv))
    by(apply combine_nth;[rewrite hmembers;exact hms|exact hcv]).
  destruct(proj2(CheckedIndexSorts.block _ _ _ _ _ index_run)m ms cv hpair)as[fvs[leaf[us[hu[ho hr]]]]].
  assert(hctxnp:ctxNumParams ctx=InductiveBlocks.bs_nP p)
    by(exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))).
  destruct(AcceptedHoleContext.member_facts C M H env0 env1 model0 model1 phi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth01 types index_fields m cv hcv)as[hfree[hbound[hp[hsort'[hlen htype]]]]].
  pose proof(AcceptedHoleContext.parameters_fit C M H env0 env1 env2 model0 model1 cval2 phi ops rawp p isRec cvs ctx holes g pre base
    block_run context_run growth01 growth12 defeq types gen_params gen_np prefix_run values hv m cv hcv)as hfit.
  assert(hcheck:checkConstantVal ops env0 cv=ret tt)
    by(exact(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ htele))))).
  pose proof(SourceDeclaration.checked_scope _ _ _ hcheck)as hclosed.
  assert(hlookup:Env_find env1(cv_name cv)=Some(CIInd cv(InductiveBlocks.blockCapsAt p m isRec))).
  { destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ block_run)as[a[rest[b[s[qs[h1[h2[h3[h4[h5[h6 he]]]]]]]]]]].
    rewrite he;exact(FormerLookupFacts.lookup cvs p isRec 0 env0 ltac:(rewrite hnames;exact unique)m cv hcv). }
  assert(hname:nth_error(ctxNames ctx)m=Some(cv_name cv))by(rewrite <-hnames,nth_error_map,hcv;reflexivity).
  destruct(metadata m(cv_name cv)hname)as[ci[hci hlps]];rewrite hlookup in hci;inversion hci;subst ci;cbn[toConstantVal]in hlps.
  assert(hall:forall psi rho,WellDenoted cval1 env1 psi rho(cv_type cv) /\IsTy(interp cval1 env1 psi rho(cv_type cv))).
  { exact(SourceLevelSupport.raw_type env1 model1 _ _ hlookup hclosed). }
  assert(hi:InductiveBlocks.stripPis(InductiveBlocks.ms_nIdx ms)(InductiveBlocks.mkPis(ids m)(ESort(FormerCheckFacts.sort cv)))=
    Some(ids m,ESort(FormerCheckFacts.sort cv))).
  { assert(hlenids:length(ids m)=InductiveBlocks.ms_nIdx ms).
    { rewrite(index_fields m cv hcv),hctxnp,hnp;exact(proj1(proj2(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ htele))). }
    rewrite <-hlenids;apply IndexOpening.strip_mkPis. }
  unfold level;rewrite(nth_error_nth _ _ []hu).
  rewrite <-hctxnp in ho,hr.
  eapply RestrictedIndexBounds.checked with(np:=ctxNumParams ctx)(ni:=InductiveBlocks.ms_nIdx ms)(e:=cv_type cv)
    (fvs:=fvs)(leaf:=leaf)(ps:=FormerCheckFacts.parameters(ctxNumParams ctx)cv)
    (body:=InductiveBlocks.mkPis(ids m)(ESort(FormerCheckFacts.sort cv)))(tail:=ESort(FormerCheckFacts.sort cv))
    (s:=InductiveBlocks.bs_resSort p);try eassumption.
  rewrite <-hlps;exact(proj1 hclosed).
Qed.
Theorem propositions:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<length(ctxNames ctx)->Level_eval phi(level ctx rows m)=0->
  TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Proof. intros values hv m hm hz;pose proof(bounded values hv m hm)as hb;rewrite hz in hb;exact(CheckedIndexBounds.bound_zero C M _ _ hb). Qed.
End Bounds.
End AcceptedIndexBounds.
Print Assumptions AcceptedIndexBounds.propositions.
