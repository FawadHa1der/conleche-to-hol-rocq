(** A checked reduce identity makes the exact ofReduce implication valid.
    The retained identity is supplied by SourceReduceCertificate.installed;
    the equality interpretation is the model's installed Eq law. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel EnvExtend EnvironmentGrowth
  BasisSyntax BlockInstall CoreReduction LiteralSound SourceKnot SourceServices SourceAxiomPins
  SourceTrustStage SourceReduceCertificate SourceIdentityCertificate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOfReduceModel.
Import BlockInstallation CoreReduction.
Module T:=SourceTrustStage.
Section Model.
Context {V:Type} `{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env).
Let cv:=em_cval m.
Definition Identity c:=forall phi rho a,
  a ∈ˢ interp cv env phi rho(T.reduceElemTy c) ->
  app(interp cv env phi rho(EConst c[]))a=a.
Lemma point_pi : forall A B,(forall a,a ∈ˢ A ->pt ∈ˢ B a) ->
  (forall a,a ∈ˢ A ->IsTy(B a)) ->pt ∈ˢ piV A B.
Proof.
  intros A B hm ht;rewrite <-(@lamV_eq_pt V ST A(fun _=>pt)ltac:(intros;reflexivity)).
  apply lamV_mem;assumption.
Qed.
Lemma elem_universe : forall c,T.reduceElemOk env c=true ->forall phi rho,
  interp cv env phi rho(T.reduceElemTy c) ∈ˢ typeU 1.
Proof.
  intros c hc phi rho;rewrite SourceReduceCertificate.element_name.
  pose proof(@LiteralSound.infer_mono env[](T.reduceElemName c)(ESort(LSucc LZero))
    (SourceReduceCertificate.element_decl env c hc)eq_refl)as hi.
  exact(proj2(proj2(proj2(@infer_sound V ST env m phi[] _ _ hi rho I)))).
Qed.
Theorem member : forall n,
  SourceAxiomPins.eqPresent env=true ->T.reduceElemOk env(T.ofReduceOp n)=true ->
  Identity(T.ofReduceOp n) ->forall phi rho,pt ∈ˢ interp cv env phi rho(cv_type(T.ofReduceRaw n)).
Proof.
  intros n he ht identity phi rho.
  pose proof(SourceAxiomPins.eq_present env he)as hEq.
  pose proof(elem_universe(T.ofReduceOp n)ht phi rho)as hA.
  set(c:=T.ofReduceOp n)in *.
  assert(hEqLaw:forall a b,a ∈ˢ interp cv env phi rho(T.reduceElemTy c) ->
    b ∈ˢ interp cv env phi rho(T.reduceElemTy c) ->
    app(app(app(interp cv env phi rho(EConst eqName[LSucc LZero]))
      (interp cv env phi rho(T.reduceElemTy c)))a)b=eqv a b).
  { intros a b ha hb;cbn[interp];rewrite hEq.
    exact(@em_eq_law V ST env m BasisSyntax.eqRaw(LSucc LZero)phi _ a b hEq hA ha hb). }
  unfold T.ofReduceRaw;fold c;cbn[cv_type].
  rewrite SourceReduceCertificate.element_name in *.
  cbn[BasisSyntax.ap3 interp push].
  apply point_pi;[intros a ha|intros;apply IsTy_piV].
  apply point_pi;[intros b hb|intros;apply IsTy_piV].
  assert(hred:app(interp cv env phi rho(EConst c[]))a=a).
  { apply identity;rewrite SourceReduceCertificate.element_name;exact ha. }
  assert(hreq:app(interp cv env phi rho(EConst c[]))a ∈ˢ interp cv env phi rho(EConst(T.reduceElemName c)[])).
  { rewrite hred;exact ha. }
  specialize(hEqLaw a b ha hb).
  change(pt ∈ˢ piV
    (app(app(app(interp cv env phi rho(EConst eqName[LSucc LZero]))
      (interp cv env phi rho(EConst(T.reduceElemName c)[])))
      (app(interp cv env phi rho(EConst c[]))a))b)
    (fun _=>app(app(app(interp cv env phi rho(EConst eqName[LSucc LZero]))
      (interp cv env phi rho(EConst(T.reduceElemName c)[])))a)b)).
  rewrite hred,hEqLaw;apply point_pi;[intros p hp;apply mem_eqv_iff in hp as[_ ->];apply pt_mem_eqv_refl|].
  intros;left;apply truthVal_mem_univ_zero.
Qed.
Variables(r:Calls)(calls:forall phi,SourceKnot.Sound env m phi r).
Let ops:=checkerOps r.
Definition install : forall header,
  checkConstantVal ops env header=ret tt ->T.ofReduceAxOk env header=true ->
  Identity(T.ofReduceOp(cv_name header)) ->
  {out:EnvModel(mkEnv(CIAxiom header::env_consts env)(env_tables env)) &
    EnvironmentGrowth.Grows env cv(mkEnv(CIAxiom header::env_consts env)(env_tables env))(em_cval out)}.
Proof.
  intros header hc hok hid.
  unfold T.ofReduceAxOk in hok;apply andb_true_iff in hok as[hguards hpin].
  apply andb_true_iff in hguards as[hguards hstored];apply andb_true_iff in hguards as[he ht].
  apply SourceAxiomPins.matchesPin_spec in hpin.
  assert(htype:cv_type header=cv_type(T.ofReduceRaw(cv_name header))).
  { rewrite hpin at 1;unfold T.ofReducePinA,T.ofReduceNatA,T.ofReduceBoolA,T.ofReduceRaw,T.ofReduceOp.
    destruct(Name_eqb(cv_name header)T.ofReduceNatName);reflexivity. }
  assert(hmember:forall phi rho,pt ∈ˢ interp cv env phi rho(cv_type header)).
  { intros phi rho;rewrite htype;exact(member(cv_name header)he ht hid phi rho). }
  unshelve epose(out:=extend_EnvModel_general env m(CIAxiom header)(fun _=>pt)
    (proj1(checkConstantVal_inv ops env header hc))
    (fun _ _ _=>eq_refl)
    (fun phi rho=>conj(proj1(SourceServices.checked_type env m r calls header hc phi rho))
      (conj(proj2(SourceServices.checked_type env m r calls header hc phi rho))(hmember phi rho)))
    _ _ _ _).
  - intros v hv;discriminate.
  - intro hfalse;pose proof(proj1(proj2(checkConstantVal_inv ops env header hc)))as hn.
    change(cv_name header=falseName)in hfalse;rewrite hfalse in hn;vm_compute in hn;discriminate.
  - intro hempty;pose proof(proj1(proj2(checkConstantVal_inv ops env header hc)))as hn.
    change(cv_name header=emptyName)in hempty;rewrite hempty in hn;vm_compute in hn;discriminate.
  - intro heq;pose proof(proj1(proj2(checkConstantVal_inv ops env header hc)))as hn.
    change(cv_name header=eqName)in heq;rewrite heq in hn;vm_compute in hn;discriminate.
  - exists out;apply EnvironmentGrowth.grows_step;[constructor|].
    exact(proj1(checkConstantVal_inv ops env header hc)).
Defined.
End Model.
End SourceOfReduceModel.
Print Assumptions SourceOfReduceModel.member.
Print Assumptions SourceOfReduceModel.install.
