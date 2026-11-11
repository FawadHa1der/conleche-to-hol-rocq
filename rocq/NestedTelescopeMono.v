(** The telescope case of full nested monotonicity induction, retaining
    source annotations in the context while semantic fitting uses the
    actual normalized field domains. Both source context satisfactions
    are derived from the field induction result and its reading theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono FlatPosMono FlatTeleAcc SourceFrame SourceClaims SourceVariableBindings
  SourceOpenBindings OpenCanonicalContext ParameterContextBridge SourceFramedReading
  NestedPosDeriv SourceNestedReading NestedMonoMotive.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTelescopeMono.
Import BlockInstallation BlockPositivity OpenTyping.
Section Telescope.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem nil:forall prog d cur,NestedMonoMotive.Telescope env model phi ctx prog d cur[].
Proof. intros prog d cur vars size bound known r depth frame typed satisfied;exact I. Qed.
Theorem cons:forall prog d a b kind nd fields trees,
  NestedPositivity.PosD ops env ctx(NestedPositivity.field prog d 0 a kind nd)trees->
  NestedMonoMotive.Field env model phi ctx prog d a nd->
  NestedMonoMotive.Telescope env model phi ctx prog(S d)(instantiate1 b(EFVar d a)0)fields->
  NestedMonoMotive.Telescope env model phi ctx prog d(EForall a b)(nd::fields).
Proof.
  intros prog d a b kind nd fields trees deriv field tail vars size bound known r depth frame typed satisfied.
  subst d;change(SourceVariableBindings.Known vars(EApp a b))in known.
  apply SourceVariableBindings.known_app in known as[known_a known_b].
  pose proof(ParameterContextBridge.domain cval env phi _ _ a b typed)as typed_a.
  pose proof(field vars eq_refl bound known_a r depth frame typed_a satisfied)as monotone.
  change(HoleMonotonicity.MonoOn cval env phi r(readAt(length vars)nd)/\
    HoleMonotonicity.TeleMonoOn cval env phi(HoleMonotonicity.under cval env phi r(readAt(length vars)nd))
      (FlatTelescopeAccessibility.readFields(S(length vars))fields)).
  split;[exact monotone|].
  apply(tail(vars++[EFVar(length vars)a])).
  - rewrite length_app;cbn[length];lia.
  - apply SourceOpenBindings.snoc;[exact bound|exact(proj1 typed_a)|exact known_a].
  - apply SourceVariableBindings.known_instantiate.
    + apply SourceVariableBindings.known_append;exact known_b.
    + apply SourceOpenBindings.append_var;exact known_a.
  - lia.
  - apply FlatPositivityMono.holeFrame_under;assumption.
  - rewrite OpenCanonicalContext.context_snoc.
    exact(ParameterContextBridge.open_equal cval env phi _ _ a a b typed(fun _ _=>eq_refl)).
  - intros s s'[x[rho[rho'[-> [-> [related member]]]]]].
    destruct(satisfied rho rho' related)as[old old'].
    assert(equal:forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
      interp cval env phi rho(readAt(length vars)a)=interp cval env phi rho(readAt(length vars)nd)).
    { intros rho0 sat;exact(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv rho0
        ltac:(exists(SourceVariableBindings.ContextOf vars);exact(conj typed_a sat)))). }
    assert(member':x ∈ˢ interp cval env phi rho'(readAt(length vars)nd))by(exact(monotone rho rho' related x member)).
    rewrite OpenCanonicalContext.context_snoc;split;apply Sat_cons;split;[exact old| |exact old'|].
    + destruct(proj2(proj2 typed_a)rho old)as[_[denoted type]];split;[exact denoted|split;[exact type|]].
      rewrite equal by exact old;exact member.
    + destruct(proj2(proj2 typed_a)rho' old')as[_[denoted type]];split;[exact denoted|split;[exact type|]].
      rewrite equal by exact old';exact member'.
Qed.
End Telescope.
End NestedTelescopeMono.
Print Assumptions NestedTelescopeMono.cons.
