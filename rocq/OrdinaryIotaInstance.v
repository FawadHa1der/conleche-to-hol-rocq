(** A named installed ordinary-recursor instance. Its laws refer to
    actual stored rules and named values, and persist through fresh declaration
    growth. This record is constructed from accepted blocks separately; it is
    not an additional set-theoretic primitive or a checker soundness axiom. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax BlockInstall Denotes Semantics SpineModel EnvironmentGrowth GrowingReading
  NonpointRule NonpointMajor NonpointRuleSource SourceConstants SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module OrdinaryIotaInstance.
Import BlockInstallation.
Section Instance.
Context{V:Type}{ST:SetTheory V}.
Record Holds(cval:Name->(Name->nat)->V)(env:Env)(base:nat->V)(theta:Name->nat)
  (rcv:ConstantVal)(us:list Level)(mi rp:nat)(rules:list RecRule):Prop:={
  rec_lookup:Env_find env(cv_name rcv)=Some(CIRec rcv mi rp rules);
  levels_length:length us=length(cv_lparams rcv);
  prefix_le:rp<=mi;
  ctor_lookup:forall rule,In rule rules->exists cv np nf,Env_find env(rr_ctor rule)=Some(CICtor cv np nf);
  rhs_scope:forall rule,In rule rules->SourceConstants.ClosedWithParams(cv_lparams rcv)(rr_rhs rule);
  major_law:NonpointMajor.Law(interp cval env theta base(EConst(cv_name rcv)us))mi;
  rule_law:forall rule ctorUs,In rule rules->
    NonpointRule.Law cval env theta(instantiateLevels(cv_lparams rcv)us(rr_rhs rule))
      (interp cval env theta base(EConst(cv_name rcv)us))
      (interp cval env theta base(EConst(rr_ctor rule)ctorUs))
      (interp cval env theta base(instantiateLevels(cv_lparams rcv)us(rr_rhs rule)))
      mi rp(rr_ctorParams rule)(rr_nfields rule)
}.
Lemma constant_growth:forall env cval env' cval',EnvironmentGrowth.Grows env cval env' cval'->
  forall name ci,Env_find env name=Some ci->forall theta rho us,
  interp cval' env' theta rho(EConst name us)=interp cval env theta rho(EConst name us).
Proof.
  intros env cval env' cval' hg name ci hf theta rho us.
  destruct(EnvironmentGrowth.grows_find_value hg name hf)as[hf' hv];cbn[interp];rewrite hf,hf';apply hv.
Qed.
Theorem grows:forall env cval env' cval',EnvironmentGrowth.Grows env cval env' cval'->
  forall base theta rcv us mi rp rules,Holds cval env base theta rcv us mi rp rules->
  Holds cval' env' base theta rcv us mi rp rules.
Proof.
  intros env cval env' cval' hg base theta rcv us mi rp rules[hr hu hp hc hs hm hl];constructor.
  - exact(proj1(EnvironmentGrowth.grows_find_value hg _ hr)).
  - exact hu.
  - exact hp.
  - intros rule hi;destruct(hc rule hi)as[cv[np[nf hf]]];exists cv,np,nf;exact(proj1(EnvironmentGrowth.grows_find_value hg _ hf)).
  - exact hs.
  - rewrite(constant_growth _ _ _ _ hg _ _ hr);exact hm.
  - intros rule ctorUs hi.
    destruct(hc rule hi)as[cv[np[nf hf]]].
    pose proof(hl rule ctorUs hi)as law.
    destruct(NonpointRule.rhs_reading _ _ _ _ _ _ _ _ _ _ _ law base)as[hw _].
    rewrite(constant_growth _ _ _ _ hg _ _ hr),(constant_growth _ _ _ _ hg _ _ hf),
      (proj1(GrowingReading.typed _ _ _ _ hg _ _ _ hw)).
    exact(NonpointRule.grows _ _ _ _ hg _ _ _ _ _ _ _ _ _ law).
Qed.
Theorem selected:forall env(model:EnvModel env)base theta rcv us mi rp rules,
  Holds(em_cval model)env base theta rcv us mi rp rules->forall name ctorUs rule d xs ys,
  List.find(fun r=>Name_eqb(rr_ctor r)name)rules=Some rule->length xs=mi->length ys=rr_ctorParams rule+rr_nfields rule->
  SourceClaims.Red env model theta d(NonpointRuleSource.call(cv_name rcv)us name ctorUs xs ys)
    (NonpointRuleSource.reduct(instantiateLevels(cv_lparams rcv)us(rr_rhs rule))rp(rr_ctorParams rule)xs ys).
Proof.
  intros env model base theta rcv us mi rp rules h name ctorUs rule d xs ys hf hx hy.
  apply find_some in hf as[hin hn];apply Name_eqb_eq in hn;subst name.
  destruct(SourceConstants.inst_closed _ _ _(levels_length _ _ _ _ _ _ _ _ _ h)
    (rhs_scope _ _ _ _ _ _ _ _ _ h rule hin))as[hrf hrb].
  eapply(NonpointRuleSource.reduction env model theta base);[exact hrf|exact hrb| |exact hx|exact hy].
  exact(rule_law _ _ _ _ _ _ _ _ _ h rule ctorUs hin).
Qed.
End Instance.
End OrdinaryIotaInstance.
Print Assumptions OrdinaryIotaInstance.grows.
Print Assumptions OrdinaryIotaInstance.selected.
