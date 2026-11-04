(** The source opaque gate compares an applied value with its one fresh
    argument. This yields an identity law in both the strict and proof-point
    regimes; a Type declaration alone is not assumed to be strict. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping LiteralSound
  SourceFrame SourceContext SourceConstants SourceClaims SourceReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIdentityCertificate.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Definition ty c:=EConst c[].
Definition arg c:=EFVar 0(ty c).
Lemma arg_frame : forall c,Frame 1(arg c).
Proof.
  intro c;split;[reflexivity|split;[reflexivity|]].
  intros l[<-|h];[reflexivity|contradiction].
Qed.
Section Identity.
Context {V:Type} `{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(c:Name).
Hypothesis declared:LiteralSound.MonoDecl env c(ESort(LSucc LZero)).
Let cv:=em_cval m.
Lemma grade : forall rho,GradedTy cv env phi rho(ty c).
Proof.
  intro rho;pose proof(@LiteralSound.infer_mono env[]c(ESort(LSucc LZero))declared eq_refl)as hi.
  destruct(@infer_sound V ST env m phi[](ty c)(ESort(LSucc LZero))hi rho I)as[hw[_[_ hm]]].
  split;[exact hw|exact(IsTy_of_mem_typeU hm)].
Qed.
Lemma argument_context : CtxOkS cv env phi 1[ty c](arg c).
Proof.
  split;[reflexivity|intros i A hi].
  destruct hi as[he|hi];[inversion he;subst i A|contradiction].
  split;[lia|split;[reflexivity|exists(ty c);split;reflexivity]].
Qed.
Lemma argument_grade : forall rho,LeavesGr cv env phi 1(arg c)rho.
Proof.
  intros rho i A hi;destruct hi as[he|hi];[inversion he;subst i A;apply grade|contradiction].
Qed.
Theorem identity : forall value,
  hasFvar value=false ->bvarBound value=0 ->
  (forall rho,WellDenoted cv env phi rho value /\
    interp cv env phi rho value ∈ˢ interp cv env phi rho(EForall(ty c)(ty c))) ->
  SourceClaims.DefEq env m phi 1(EApp value(arg c))(arg c) ->
  forall rho a,a ∈ˢ interp cv env phi rho(ty c) ->app(interp cv env phi rho value)a=a.
Proof.
  intros value hf hb hv he rho a ha.
  set(rhoa:=push a rho).
  destruct(hv rhoa)as[hwv hmv];destruct(grade rhoa)as[hwA htA].
  assert(hma:app(interp cv env phi rhoa value)a ∈ˢ interp cv env phi rhoa(ty c)).
  { exact(app_mem_piV hmv ha). }
  assert(hsat:Sat cv env phi[ty c]rhoa).
  { apply Sat_cons;split;[exact I|destruct(grade rho)as[hw ht];exact(conj hw(conj ht ha))]. }
  assert(hfc:Frame 1 value)by(apply SourceConstants.closed_frame;assumption).
  assert(hctx:CtxOkS cv env phi 1[ty c]value).
  { apply ctx_nil_leaves;[reflexivity|apply SourceConstants.closed_leaves;exact hf]. }
  assert(hgr:LeavesGr cv env phi 1 value rhoa).
  { intros i A hi;rewrite(SourceConstants.closed_leaves value hf)in hi;contradiction. }
  assert(hr:readAt 1 value=value)by(unfold readAt;apply closeN_of_no_fvar;exact hf).
  assert(hwapp:WellDenoted cv env phi rhoa(readAt 1(EApp value(arg c)))).
  { change(WellDenoted cv env phi rhoa(EApp(readAt 1 value)(EBVar 0)));rewrite hr.
    split;[exact hwv|split;[exact I|]].
    set(A:=interp cv env phi rhoa(ty c)).
    destruct(classic_em(isPropFibres A(fun _=>A)))as[hp|hp].
    - exists true,A,(fun _=>A);split;[rewrite <- (piV_true hp);exact hmv|].
      split;[exact ha|split;[intros _;exact hp|discriminate]].
    - exists false,A,(fun _=>A);split;[rewrite <- (piV_false hp);exact hmv|].
      split;[exact ha|split;[discriminate|intros _;exact htA]]. }
  assert(heq:app(interp cv env phi rhoa value)a=a).
  { apply(IsTy_eq_of_ne_pt htA hma ha);intros hn hn'.
    pose proof(he[ty c]rhoa(proj2(SourceReduction.frame_app 1 value(arg c))(conj hfc(arg_frame c)))
      (arg_frame c)(proj2(ctx_app cv env phi 1[ty c]value(arg c))(conj hctx argument_context))
      argument_context hsat)as hx.
    assert(hga:LeavesGr cv env phi 1(EApp value(arg c))rhoa).
    { intros i A hi;apply in_app_iff in hi;destruct hi as[hi|hi];[exact(hgr i A hi)|exact(argument_grade rhoa i A hi)]. }
    specialize(hx hga(argument_grade rhoa)hwapp I).
    change(app(interp cv env phi rhoa(readAt 1 value))a<>pt ->a<>pt ->
      app(interp cv env phi rhoa(readAt 1 value))a=a)in hx.
    rewrite hr in hx;exact(hx hn hn'). }
  rewrite <- (interp_closed cv env phi value rhoa rho)by(apply bounded_spec;lia);exact heq.
Qed.
End Identity.
End SourceIdentityCertificate.
Print Assumptions SourceIdentityCertificate.identity.
