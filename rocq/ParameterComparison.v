(** Actual successful parameter comparisons transfer telescope membership.
    Each declaration keeps its own free-variable annotations throughout the
    opening; only the checked domain readings are identified. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono FlatTeleAcc SourceFrame SourceContext SourceClaims
  SourceConstants ParameterContextBridge SpecializedTelescopeDomains FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterComparison.
Import BlockInstallation BlockPositivity OpenTyping SourceFrame SourceContext.
Lemma checked_rows:forall ops env kind off fvs doms n,
  checkDomsAt ops env kind off fvs doms n=ret tt->forall j a b,
  j<n->nth_error fvs j=Some a->nth_error doms j=Some b->
  opDefEq ops env(off+j)(fvarTypeD a)b=ret true.
Proof.
  intros ops env kind off fvs doms n;induction n;intros hc j a b hj ha hb;[lia|].
  cbn[checkDomsAt]in hc;apply bind_ok in hc as[a'[ha' hc]];apply unwrap_ok in ha'.
  apply bind_ok in hc as[b'[hb' hc]];apply unwrap_ok in hb'.
  apply bind_ok in hc as[ok[he hc]];apply bind_ok in hc as[[][hg hc]].
  apply guard_ok in hg as[hg _];subst ok.
  destruct(Nat.eq_dec j n)as[hn|hn].
  - subst j;rewrite ha in ha';inversion ha';rewrite hb in hb';inversion hb';subst;exact he.
  - exact(IHn hc j a b ltac:(lia)ha hb).
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Let cv:=em_cval m.
Hypothesis defeq_calls:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env m phi d a b.
Lemma domain_eq:forall gamma d a b,
  ParameterContextBridge.FramedType cv env phi gamma d a->
  ParameterContextBridge.FramedType cv env phi gamma d b->
  opDefEq ops env d a b=ret true->forall rho,Sat cv env phi gamma rho->
  interp cv env phi rho(readAt d a)=interp cv env phi rho(readAt d b).
Proof.
  intros gamma d a b[hfa[hca hsa]][hfb[hcb hsb]]hc rho hs.
  destruct(hsa rho hs)as[hga[hwa hta]];destruct(hsb rho hs)as[hgb[hwb htb]].
  exact(defeq_calls d a b hc gamma rho hfa hfb hca hcb hs hga hgb hwa hwb(IsTy_ne_pt hta)(IsTy_ne_pt htb)).
Qed.
Theorem opened_fit:forall n a b d as_ aleaf bs bleaf,
  openPisAtFvars n a d=Some(as_,aleaf)->openPisAtFvars n b d=Some(bs,bleaf)->
  (forall j x y,j<n->nth_error bs j=Some x->nth_error as_ j=Some y->
    opDefEq ops env(d+j)(fvarTypeD x)(fvarTypeD y)=ret true)->
  forall gamma,ParameterContextBridge.FramedType cv env phi gamma d a->
  ParameterContextBridge.FramedType cv env phi gamma d b->forall rho,
  Sat cv env phi gamma rho->forall xs,
  (HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields d(map fvarTypeD bs))xs<->
   HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields d(map fvarTypeD as_))xs).
Proof.
  induction n;intros a b d as_ aleaf bs bleaf ha hb rows gamma hfa hfb rho hs xs.
  - cbn[openPisAtFvars]in ha,hb;inversion ha;inversion hb;reflexivity.
  - destruct a;cbn[openPisAtFvars]in ha;try discriminate.
    destruct b;cbn[openPisAtFvars]in hb;try discriminate.
    destruct(openPisAtFvars n(instantiate1 a2(EFVar d a1)0)(S d))as[[aa az]|]eqn:hao;try discriminate.
    destruct(openPisAtFvars n(instantiate1 b2(EFVar d b1)0)(S d))as[[bb bz]|]eqn:hbo;try discriminate.
    inversion ha;inversion hb;subst as_ aleaf bs bleaf.
    assert(he:forall r,Sat cv env phi gamma r->interp cv env phi r(readAt d b1)=interp cv env phi r(readAt d a1)).
    { apply(domain_eq gamma d b1 a1(ParameterContextBridge.domain cv env phi gamma d b1 b2 hfb)
        (ParameterContextBridge.domain cv env phi gamma d a1 a2 hfa)).
      replace d with(d+0)by lia;exact(rows 0(EFVar d b1)(EFVar d a1)ltac:(lia)eq_refl eq_refl). }
    destruct xs as[|x xs];[reflexivity|].
    cbn[map fvarTypeD FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit];rewrite(he rho hs).
    split;intros[hx hxs];split;[exact hx| |exact hx|].
    all:assert(hsat:Sat cv env phi(readAt d a1::gamma)(push x rho)).
    all:try(specialize(ParameterContextBridge.domain cv env phi gamma d a1 a2 hfa)as[_[_ hh]];
      destruct(hh rho hs)as[_[hw ht]];apply Sat_cons;repeat split;assumption).
    all:pose proof(IHn _ _ _ _ _ _ _ hao hbo)as ih.
    all:assert(hr:forall j y z,j<n->nth_error bb j=Some y->nth_error aa j=Some z->
      opDefEq ops env(S d+j)(fvarTypeD y)(fvarTypeD z)=ret true).
    all:try(intros j y z hj hy hz;replace(S d+j)with(d+S j)by lia;apply(rows(S j)y z);[lia|exact hy|exact hz]).
    all:specialize(ih hr(readAt d a1::gamma)
      (ParameterContextBridge.open_equal cv env phi gamma d a1 a1 a2 hfa ltac:(intros;reflexivity))
      (ParameterContextBridge.open_equal cv env phi gamma d a1 b1 b2 hfb he)(push x rho)hsat xs).
    + exact(proj1 ih hxs).
    + exact(proj2 ih hxs).
Qed.
Lemma closed_framed:forall e,hasFvar e=false->bvarBound e=0->
  (forall rho,WellDenoted cv env phi rho e /\ IsTy(interp cv env phi rho e))->
  ParameterContextBridge.FramedType cv env phi [] 0 e.
Proof.
  intros e hf hb ht;split;[exact(SourceConstants.closed_frame 0 e hf hb)|].
  destruct(ctx_nil_leaves cv env phi 0 [] e eq_refl(SourceConstants.closed_leaves e hf))as[hc hg].
  split;[exact hc|intros rho hs;split;[exact(hg rho hs)|]].
  unfold FlatPositivityMono.TypeAt,readAt;rewrite closeN_of_no_fvar by exact hf;apply ht.
Qed.
Theorem agreement_fit:forall np ca cb as_ atail bs btail,
  FormerCheckFacts.ParameterAgreement ops env np ca cb->
  hasFvar(cv_type ca)=false->bvarBound(cv_type ca)=0->
  hasFvar(cv_type cb)=false->bvarBound(cv_type cb)=0->
  (forall rho,WellDenoted cv env phi rho(cv_type ca) /\ IsTy(interp cv env phi rho(cv_type ca)))->
  (forall rho,WellDenoted cv env phi rho(cv_type cb) /\ IsTy(interp cv env phi rho(cv_type cb)))->
  InductiveBlocks.stripPis np(cv_type ca)=Some(as_,atail)->
  InductiveBlocks.stripPis np(cv_type cb)=Some(bs,btail)->forall rho xs,
  (HoleMonotonicity.SpineFit cv env phi rho bs xs<->HoleMonotonicity.SpineFit cv env phi rho as_ xs).
Proof.
  intros np ca cb as_ atail bs btail[ps[body[qs[rest[hp[hq[hl hc]]]]]]]hca hba hcb hbb hta htb ha hb rho xs.
  assert(hsa:FlatPositivityMono.Scoped 0(cv_type ca))by(split;[apply wscoped_range;apply SourceConstants.closed_scoped;exact hca|exact hba]).
  assert(hsb:FlatPositivityMono.Scoped 0(cv_type cb))by(split;[apply wscoped_range;apply SourceConstants.closed_scoped;exact hcb|exact hbb]).
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hp hsa _ _ ha)as hpa.
  pose proof(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ hq hsb _ _ hb)as hqb.
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hpa by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ ha);destruct hsa;lia).
  rewrite SpecializedTelescopeDomains.closeFields_no_free in hqb by(apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ hb);destruct hsb;lia).
  rewrite <-hpa,<-hqb;refine(opened_fit np _ _ _ _ _ _ _ hp hq _ [] _ _ rho I xs).
  - intros j x y hj hx hy;apply(checked_rows ops env Invalid 0 qs(map fvarTypeD ps)np hc j x(fvarTypeD y)hj hx).
    rewrite nth_error_map,hy;reflexivity.
  - exact(closed_framed _ hca hba hta).
  - exact(closed_framed _ hcb hbb htb).
Qed.
End Reading.
End ParameterComparison.
Print Assumptions ParameterComparison.opened_fit.
Print Assumptions ParameterComparison.agreement_fit.
