(** The real opaque installation and its depth-one certificate construct
    the semantic identity retained for the later ofReduce axiom branch. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax SyntaxEquality Denotes Semantics EnvExtend
  EnvironmentGrowth BasisSyntax BlockInstall CoreReduction CoreNative LiteralSound SourceKnot SourceServices
  SourceValues SourceAxiomPins SourceTrustStage SourceIdentityCertificate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReduceCertificate.
Import BlockInstallation CoreReduction.
Module T:=SourceTrustStage.
Lemma element_name : forall c,T.reduceElemTy c=EConst(T.reduceElemName c)[].
Proof. intro c;unfold T.reduceElemTy,T.reduceElemName;destruct(Name_eqb c T.reduceNatName);reflexivity. Qed.
Lemma element_decl : forall env c,T.reduceElemOk env c=true ->
  LiteralSound.MonoDecl env(T.reduceElemName c)(ESort(LSucc LZero)).
Proof.
  intros env c h;unfold T.reduceElemOk,T.reduceElemName in *.
  destruct(Name_eqb c T.reduceNatName).
  - destruct(Env_find env natName)as[ci|]eqn:hf;[|discriminate].
    apply ci_eqb_true in h;subst ci;exists BasisSyntax.natRaw;auto.
  - destruct(Env_find env CoreNative.boolName)as[ci|]eqn:hf;[destruct ci|];try discriminate.
    apply SourceAxiomPins.matchesPin_spec in h;subst val;exists(CIInd T.boolCvA caps);auto.
Qed.
Lemma stored_header : forall env cv,
  T.reduceStoredOk(mkEnv(CIAxiom cv::env_consts env)(env_tables env))(cv_name cv)=true ->
  cv=T.reduceOpCvA(cv_name cv).
Proof.
  intros env cv h;unfold T.reduceStoredOk in h.
  assert(hlookup:Env_find(mkEnv(CIAxiom cv::env_consts env)(env_tables env))(cv_name cv)=Some(CIAxiom cv)).
  { exact(Env_find_prepend_same env(CIAxiom cv)). }
  rewrite hlookup in h;apply SourceAxiomPins.matchesPin_spec;exact h.
Qed.
Lemma pinned_type : forall c,cv_type(T.reduceOpCvA c)=EForall(T.reduceElemTy c)(T.reduceElemTy c).
Proof.
  intro c;unfold T.reduceOpCvA,T.reduceNatCvA,T.reduceBoolCvA,T.reduceOpRaw,T.reduceElemTy.
  destruct(Name_eqb c T.reduceNatName);reflexivity.
Qed.
Section Certificate.
Context {V:Type} `{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(r:Calls).
Hypothesis calls:forall phi,SourceKnot.Sound env m phi r.
Let ops:=checkerOps r.
Theorem identity : forall cv value out,
  T.opaque ops env cv value=ret out ->Name_mem(cv_name cv)T.reduceOpNames=true ->
  forall phi rho a,a ∈ˢ interp(em_cval m)env phi rho(T.reduceElemTy(cv_name cv)) ->
    app(interp(em_cval m)env phi rho value)a=a.
Proof.
  intros cv value out hr hn.
  destruct(T.opaque_run ops env cv value out hr)as[hc[hv hg]].
  specialize(hg hn);destruct(T.certificate ops env out(cv_name cv)value hg)as[hs[he[hp[hd0 hd1]]]].
  destruct(SourceValues.opaque_run ops env cv value out hv)as[hvalue ->].
  pose proof(stored_header env cv hs)as hpin.
  assert(ht:cv_type cv=EForall(T.reduceElemTy(cv_name cv))(T.reduceElemTy(cv_name cv))).
  { rewrite hpin at 1;apply pinned_type. }
  destruct(SourceValues.value_scope ops env cv value hvalue)as[hl[hf hb]].
  intros phi rho a ha;rewrite element_name in ha.
  apply(SourceIdentityCertificate.identity env m phi(T.reduceElemName(cv_name cv))
    (element_decl env(cv_name cv)he)value hf hb);[| |exact ha].
  - intro rho';pose proof(SourceValues.value_typed env m r calls cv value hc hvalue phi rho')as htyped.
    rewrite ht,!element_name in htyped;exact htyped.
  - apply(SourceServices.defeq env m r calls phi 1);unfold T.reduceCertVar in hd1.
    rewrite element_name in hd1;exact hd1.
Qed.
Definition installed : forall cv value out,
  T.opaque ops env cv value=ret out ->Name_mem(cv_name cv)T.reduceOpNames=true ->
  {model:EnvModel out & EnvironmentGrowth.Grows env(em_cval m)out(em_cval model) /\
    forall phi rho a,a ∈ˢ interp(em_cval m)env phi rho(T.reduceElemTy(cv_name cv)) ->
      app(em_cval model(cv_name cv)phi)a=a}.
Proof.
  intros cv value out hr hn;destruct(T.opaque_run ops env cv value out hr)as[hc[hv hg]].
  destruct(SourceValues.opaque_install env m r calls cv value out hc hv)as[model[hgrowth hval]].
  exists model;split;[exact hgrowth|intros phi rho a ha;rewrite hval].
  unfold SourceValues.valueReading.
  destruct(SourceValues.opaque_run ops env cv value out hv)as[hvalue hout].
  pose proof(proj1(SourceValues.value_inv ops env cv value hvalue))as hbound.
  rewrite(interp_closed(em_cval m)env phi value(fun _=>empty)rho hbound).
  exact(identity cv value out hr hn phi rho a ha).
Defined.
End Certificate.
End SourceReduceCertificate.
Print Assumptions SourceReduceCertificate.identity.
Print Assumptions SourceReduceCertificate.installed.
