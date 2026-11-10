(** Exact nullary eta metadata for a newly accepted member only.
    Previous inductives are unrestricted; their own stored contracts remain
    separate from this constructor-signature construction. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SyntaxEquality EnvExtend BlockParts BlockInstall BlockPositivity
  FormerCheckFacts FormerLookupFacts BlockHoleFacts TemporarySyntaxScopes ConstructorGroupFacts CtorCheckFacts
  AcceptedBlockMetadata UnitlikeFieldShape UnitlikeIndexShape SourceNullaryEta.
Import ListNotations.
Unset Implicit Arguments.
Module NewNullaryEtaMetadata.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Lemma caps:forall p m r,caps_eta(B.blockCapsAt p m r)=true->caps_etaFields(B.blockCapsAt p m r)=0->
  caps_unitlike(B.blockCapsAt p m r)=true /\
  caps_unitParams(B.blockCapsAt p m r)=caps_etaParams(B.blockCapsAt p m r) /\
  caps_etaParams(B.blockCapsAt p m r)=B.bs_nP p /\
  exists cv,B.ms_ctors(nth m(B.bs_members p)B.defaultMember)=[(cv,0)] /\
    caps_etaCtor(B.blockCapsAt p m r)=cv_name cv.
Proof.
  intros p m r;unfold B.blockCapsAt;destruct(B.ms_ctors(nth m(B.bs_members p)B.defaultMember))as[|[cv nf][|other cs]]eqn:hc;
    cbn[caps_eta caps_etaFields caps_unitlike caps_unitParams caps_etaParams caps_etaCtor fst snd];intros he hz;try discriminate.
  subst nf;apply andb_true_iff in he as[he hr];apply andb_true_iff in he as[hi hp].
  rewrite hi,hr;split;[reflexivity|split;[reflexivity|split;[reflexivity|exists cv;split;reflexivity]]].
Qed.
Lemma group_back:forall cs np env n cv caps,
  Env_find(B.consSumCtors np cs env)n=Some(CIInd cv caps)->Env_find env n=Some(CIInd cv caps).
Proof.
  induction cs as[|[ctor nf]cs ih];intros np env n cv caps hf;[exact hf|].
  cbn[B.consSumCtors]in hf;apply ih in hf.
  destruct(Env_find_prepend_inv env(CICtor ctor np nf)(CIInd cv caps)n hf)as[[he hc]|[he hc]];[discriminate|exact hc].
Qed.
Lemma block_back:forall css np env n cv caps,
  Env_find(B.consBlockCtors np css env)n=Some(CIInd cv caps)->Env_find env n=Some(CIInd cv caps).
Proof.
  induction css as[|cs css ih];intros np env n cv caps hf;[exact hf|].
  cbn[B.consBlockCtors]in hf;apply ih in hf;exact(group_back cs np env n cv caps hf).
Qed.
Lemma checked_signature:forall ops env0 env T lps np s prop large ctor cvTa sorts,
  checkSumCtor ops env0 env T lps np 0 s prop large ctor 0 cvTa=ret(ctor,sorts)->
  exists ds,B.stripPis np(cv_type ctor)=Some(ds,mkAppN(EConst T(map LParam lps))(structPsAt 0 np)).
Proof.
  intros ops env0 env T lps np s prop large ctor cvTa sorts hr.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)
    as[_[_[ds[body[ps[ptail[tps[ttail[fvs[rest[hs[hh[hl[hp more]]]]]]]]]]]]]].
  rewrite Nat.add_0_r in hs,hl.
  rewrite firstn_all2 in hp by lia.
  exists ds;rewrite <-(mkAppN_getApp body),hh,hp in hs;exact hs.
Qed.
Section Installation.
Variables(ops:CheckerOps)(env0 env1:Env)(sourceNp:nat)(sourceDecl:list ConstantInfo)
  (rawp p:B.BlockShape)(isRec:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(sortss:list(list(list Level))).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sortss).
Let env2:=B.consBlockCtors(ctxNumParams ctx)ctors env1.
Hypothesis installed:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Let ids m:=FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs B.defaultCV).
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run). Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hm;unfold ids;rewrite(nth_error_nth _ _ B.defaultCV hm);reflexivity. Qed.
Lemma row:forall m,m<length cvs->forall ctor,B.ms_ctors(nth m(B.bs_members p)B.defaultMember)=[(ctor,0)]->
  nth_error ctors m=Some[(ctor,0)].
Proof.
  intros m hm ctor hc;destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)as[hn[hmem more]].
  assert(hlen:length cvs=length(B.bs_members p)).
  { apply(f_equal(@length Name))in hn;unfold B.memberNames in hn;rewrite !length_map in hn;rewrite hmem;exact hn. }
  assert(hpair:nth_error(combine(B.bs_members p)cvs)m=Some(nth m(B.bs_members p)B.defaultMember,nth m cvs B.defaultCV)).
  { apply UnitlikeFieldShape.combine_at;apply nth_error_nth';lia. }
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups)),nth_error_map,hpair;
    cbn[option_map fst];rewrite hc;reflexivity.
Qed.
Theorem metadata:forall T former cap,Env_find env2 T=Some(CIInd former cap)->
  In T(map cv_name cvs)->caps_eta cap=true->caps_etaFields cap=0->
  caps_unitlike cap=true /\caps_unitParams cap=caps_etaParams cap /\
  forall ctor np nf,Env_find env2(caps_etaCtor cap)=Some(CICtor ctor np nf)->
    np=caps_etaParams cap /\nf=0 /\exists ds,
      B.stripPis np(cv_type ctor)=Some(ds,mkAppN(EConst T(map LParam(cv_lparams ctor)))(structPsAt 0 np)).
Proof.
  intros T former cap hf hin he hz;pose proof(block_back ctors(ctxNumParams ctx)env1 T former cap hf)as hf1.
  apply in_map_iff in hin as[cv[hname hin]];subst T;apply In_nth_error in hin as[m hm].
  pose proof(AcceptedBlockMetadata.former_lookup ops env0 env1 rawp p isRec cvs ctx holes accepted context_run unique m cv hm)as hlookup.
  rewrite hf1 in hlookup;inversion hlookup;subst cv cap.
  destruct(caps p m isRec he hz)as[hu[hup[hparams[ctor[hrow hctor]]]]].
  split;[exact hu|split;[exact hup|]].
  assert(hmBound:m<length cvs)by(apply nth_error_Some;rewrite hm;discriminate).
  assert(hmCtx:m<length(ctxNames ctx))by(rewrite <-names,length_map;exact hmBound).
  pose proof(row m hmBound ctor hrow)as hcs.
  pose proof(installed m[(ctor,0)]hcs 0 ctor 0 eq_refl)as hinstalled.
  intros ctor' np nf hc;rewrite hctor,hinstalled in hc;inversion hc;subst ctor' np nf.
  split.
  - rewrite hparams;exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
  - split;[reflexivity|].
    pose proof(AcceptedBlockMetadata.constructor_runs ops env0 env1 rawp p isRec cvs ctx holes
      accepted context_run ids index_fields ctors sortss groups m[(ctor,0)]hcs)as hrun.
    pose proof(UnitlikeIndexShape.indices _ _ _ _ _ _ _ _ _ accepted context_run m hmCtx hu)as hid.
    unfold ids in hrun;rewrite hid in hrun;cbn[length]in hrun.
    destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun)0 ctor 0 eq_refl)as[us[hus hcheck]].
    assert(hname:nth m(ctxNames ctx)NAnon=cv_name former).
    { rewrite <-names;pose proof(f_equal(option_map cv_name)hm)as he';rewrite <-nth_error_map in he';exact(nth_error_nth _ _ NAnon he'). }
    rewrite hname in hcheck.
    assert(hlevel:cv_lparams ctor=ctxLps ctx).
    { apply(AcceptedBlockMetadata.constructor_levels _ _ _ _ _ _ _ _ _ _ _ shape_run accepted context_run ctors sortss groups ctor 0).
      apply in_concat;exists[(ctor,0)];split;[eapply nth_error_In;exact hcs|left;reflexivity]. }
    rewrite hlevel;exact(checked_signature _ _ _ _ _ _ _ _ _ _ _ _ hcheck).
Qed.
End Installation.
End NewNullaryEtaMetadata.
Print Assumptions NewNullaryEtaMetadata.metadata.
