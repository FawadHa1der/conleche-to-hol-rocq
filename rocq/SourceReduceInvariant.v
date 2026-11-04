(** Identity certificates persist through fresh declarations. The opaque
    constructor records the value actually checked, including its identity
    at the monomorphic valuation used by constant application. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth
  GrowingReading ResolvedReading BlockInstall CoreReduction LiteralSound SourceKnot SourceValues SourceTrustStage
  SourceReduceCertificate SourceOfReduceModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReduceInvariant.
Import BlockInstallation CoreReduction.
Module T:=SourceTrustStage.
Section Invariant.
Context {V:Type} `{ST:SetTheory V}.
Definition Certified env(m:EnvModel env):=forall c,
  Name_mem c T.reduceOpNames=true ->T.reduceStoredOk env c=true ->
    constsResolve env(T.reduceElemTy c)=true /\SourceOfReduceModel.Identity env m c.
Theorem empty : Certified Env_empty(@EnvModel_empty V ST).
Proof. intros c hn hs;discriminate. Qed.
Lemma stored_resolved : forall env c,T.reduceStoredOk env c=true ->constsResolve env(EConst c[])=true.
Proof.
  intros env c hs;unfold T.reduceStoredOk in hs;destruct(Env_find env c)eqn:hf;[|discriminate].
  cbn[constsResolve];unfold resolved;rewrite hf;reflexivity.
Qed.
Lemma element_resolved : forall env c,T.reduceElemOk env c=true ->constsResolve env(T.reduceElemTy c)=true.
Proof.
  intros env c hc;rewrite SourceReduceCertificate.element_name.
  destruct(SourceReduceCertificate.element_decl env c hc)as[ci[hf rest]].
  cbn[constsResolve];unfold resolved;rewrite hf;reflexivity.
Qed.
Lemma element_valuation : forall env(m:EnvModel env)c,T.reduceElemOk env c=true ->
  forall phi psi rho rho',interp(em_cval m)env phi rho(T.reduceElemTy c)=
    interp(em_cval m)env psi rho'(T.reduceElemTy c).
Proof.
  intros env m c hc phi psi rho rho';rewrite !SourceReduceCertificate.element_name.
  destruct(SourceReduceCertificate.element_decl env c hc)as[ci[hf[hl ht]]].
  cbn[interp];rewrite hf,hl;apply em_cval_congr;intro n;apply Level_substFn_nil.
Qed.
Lemma transport : forall env(m:EnvModel env)env'(m':EnvModel env'),
  EnvironmentGrowth.Grows env(em_cval m)env'(em_cval m') ->forall c,
  constsResolve env(EConst c[])=true ->constsResolve env(T.reduceElemTy c)=true ->
  SourceOfReduceModel.Identity env m c ->SourceOfReduceModel.Identity env' m' c.
Proof.
  intros env m env' m' hg c hc ht hi phi rho a ha.
  rewrite(GrowingReading.resolved env(em_cval m)env'(em_cval m')hg _ hc).
  rewrite(GrowingReading.resolved env(em_cval m)env'(em_cval m')hg _ ht)in ha;exact(hi phi rho a ha).
Qed.
Theorem conservative : forall env(m:EnvModel env)env'(m':EnvModel env'),
  EnvironmentGrowth.Grows env(em_cval m)env'(em_cval m') ->Certified env m ->
  (forall c,Name_mem c T.reduceOpNames=true ->T.reduceStoredOk env' c=true ->T.reduceStoredOk env c=true) ->
  Certified env' m'.
Proof.
  intros env m env' m' hg old reflect c hn hs.
  pose proof(reflect c hn hs)as hold;destruct(old c hn hold)as[ht hi];split.
  - exact(ResolvedReading.constsResolve_extend env env'(GrowingReading.lookup _ _ _ _ hg)_ ht).
  - exact(transport env m env' m' hg c(stored_resolved env c hold)ht hi).
Qed.
Variables(env:Env)(m:EnvModel env)(r:Calls).
Hypothesis calls:forall phi,SourceKnot.Sound env m phi r.
Let ops:=checkerOps r.
Theorem opaque_identity : forall header value out(outModel:EnvModel out),
  T.opaque ops env header value=ret out ->Name_mem(cv_name header)T.reduceOpNames=true ->
  EnvironmentGrowth.Grows env(em_cval m)out(em_cval outModel) ->
  (forall phi,em_cval outModel(cv_name header)phi=SourceValues.valueReading env m value phi) ->
  SourceOfReduceModel.Identity out outModel(cv_name header).
Proof.
  intros header value out outModel hr hn hg hval.
  destruct(T.opaque_run ops env header value out hr)as[hc[hv hcert]].
  destruct(T.certificate ops env out(cv_name header)value(hcert hn))as[hs[ht rest]].
  destruct(SourceValues.opaque_run ops env header value out hv)as[hvalue hout].
  pose proof(SourceReduceCertificate.stored_header env header)as hpin.
  rewrite hout in hs;specialize(hpin hs).
  assert(hl:cv_lparams header=[]).
  { rewrite hpin;unfold T.reduceOpCvA;destruct(Name_eqb(cv_name header)T.reduceNatName);reflexivity. }
  assert(hfind:Env_find out(cv_name header)=Some(CIAxiom header)).
  { rewrite hout;exact(Env_find_prepend_same env(CIAxiom header)). }
  intros phi rho a ha;unfold SourceOfReduceModel.Identity.
  rewrite(GrowingReading.resolved env(em_cval m)out(em_cval outModel)hg _ (element_resolved env _ ht))in ha.
  cbn[interp];rewrite hfind;cbn[toConstantVal];rewrite hl,hval;unfold SourceValues.valueReading.
  apply(SourceReduceCertificate.identity env m r calls header value out hr hn).
  rewrite(element_valuation env m(cv_name header)ht _ phi _ rho);exact ha.
Qed.
Theorem opaque_preserves : forall header value out(outModel:EnvModel out),
  Certified env m ->T.opaque ops env header value=ret out ->
  EnvironmentGrowth.Grows env(em_cval m)out(em_cval outModel) ->
  (forall phi,em_cval outModel(cv_name header)phi=SourceValues.valueReading env m value phi) ->
  Certified out outModel.
Proof.
  intros header value out outModel old hr hg hval c hn hs.
  destruct(T.opaque_run ops env header value out hr)as[hc[hv hcert]].
  destruct(SourceValues.opaque_run ops env header value out hv)as[hvalue hout].
  unfold T.reduceStoredOk in hs;destruct(Env_find out c)as[ci|]eqn:hf;[|discriminate].
  assert(hfind:Env_find(mkEnv(CIAxiom header::env_consts env)(env_tables env))c=Some ci)by(rewrite <-hout;exact hf).
  destruct(Env_find_prepend_inv env(CIAxiom header)ci c hfind)as[[he hci]|[hne hold]].
  - change(c=cv_name header)in he;subst c.
    destruct(T.certificate ops env out(cv_name header)value(hcert hn))as[hs'[ht rest]].
    split.
    + exact(ResolvedReading.constsResolve_extend env out(GrowingReading.lookup _ _ _ _ hg)_
        (element_resolved env _ ht)).
    + exact(opaque_identity header value out outModel hr hn hg hval).
  - assert(hstored:T.reduceStoredOk env c=true)by(unfold T.reduceStoredOk;rewrite hold;exact hs).
    destruct(old c hn hstored)as[ht hi];split.
    + exact(ResolvedReading.constsResolve_extend env out(GrowingReading.lookup _ _ _ _ hg)_ ht).
    + exact(transport env m out outModel hg c(stored_resolved env c hstored)ht hi).
Qed.
Definition opaque : forall header value out,
  Certified env m ->T.opaque ops env header value=ret out ->
  {outModel:EnvModel out &EnvironmentGrowth.Grows env(em_cval m)out(em_cval outModel) /\Certified out outModel}.
Proof.
  intros header value out old hr;destruct(T.opaque_run ops env header value out hr)as[hc[hv hcert]].
  destruct(SourceValues.opaque_install env m r calls header value out hc hv)as[outModel[hg hval]].
  exists outModel;split;[exact hg|exact(opaque_preserves header value out outModel old hr hg hval)].
Defined.
End Invariant.
End SourceReduceInvariant.
Print Assumptions SourceReduceInvariant.opaque_identity.
Print Assumptions SourceReduceInvariant.transport.
Print Assumptions SourceReduceInvariant.opaque.
