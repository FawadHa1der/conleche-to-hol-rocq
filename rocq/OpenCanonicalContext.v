(** Fitting an actually opened telescope satisfies its exact canonical
    source context. The context is computed from the stored annotations,
    rather than chosen existentially after proving a typing conclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc HoleMono SourceFrame SourceContext SourceConstants
  ParameterContextBridge SourceVariableBindings SourceOpenBindings SourceBindingContext.
Import ListNotations.
Unset Implicit Arguments.
Module OpenCanonicalContext.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceVariableBindings.
Module FT:=FlatTelescopeAccessibility.
Module HM:=HoleMonotonicity.
Lemma fields_append:forall xs ys d,FT.readFields d(xs++ys)=FT.readFields d xs++FT.readFields(d+length xs)ys.
Proof.
  induction xs as[|x xs ih];intros ys d;cbn[List.app FT.readFields length];[rewrite Nat.add_0_r;reflexivity|].
  rewrite ih;f_equal;f_equal;f_equal;lia.
Qed.
Lemma context_append:forall vars extra,
  ContextOf(vars++extra)=rev(FT.readFields(length vars)(map fvarTypeD extra))++ContextOf vars.
Proof. intros;unfold ContextOf;rewrite map_app,fields_append,rev_app_distr,length_map;reflexivity. Qed.
Lemma context_snoc:forall vars ty,ContextOf(vars++[EFVar(length vars)ty])=readAt(length vars)ty::ContextOf vars.
Proof. intros;rewrite context_append;reflexivity. Qed.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem residual:forall n e d fvs tail,openPisAtFvars n e d=Some(fvs,tail)->forall gamma rho,
  ParameterContextBridge.FramedType cval env phi gamma d e->Sat cval env phi gamma rho->forall xs,
  HM.SpineFit cval env phi rho(FT.readFields d(map fvarTypeD fvs))xs->
  ParameterContextBridge.FramedType cval env phi(rev(FT.readFields d(map fvarTypeD fvs))++gamma)(d+n)tail /\
  Sat cval env phi(rev(FT.readFields d(map fvarTypeD fvs))++gamma)(HM.consList xs rho).
Proof.
  induction n;intros e d fvs tail ho gamma rho ht hs xs hf.
  - cbn[openPisAtFvars]in ho;inversion ho;subst fvs tail;destruct xs;[rewrite Nat.add_0_r;exact(conj ht hs)|contradiction].
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[vs rest]|]eqn:hh;try discriminate;
      inversion ho;subst fvs tail;destruct xs as[|x xs];[contradiction|].
    cbn[map fvarTypeD FT.readFields HM.SpineFit]in hf;destruct hf as[hx hf].
    assert(hsat:Sat cval env phi(readAt d e1::gamma)(push x rho)).
    { destruct(ParameterContextBridge.domain cval env phi gamma d e1 e2 ht)as[_[_ hd]].
      destruct(hd rho hs)as[_[hw hty]];apply Sat_cons;repeat split;assumption. }
    pose proof(IHn _ _ _ _ hh(readAt d e1::gamma)(push x rho)
      (ParameterContextBridge.open_equal cval env phi gamma d e1 e1 e2 ht ltac:(intros;reflexivity))hsat xs hf)as hg.
    cbn[map fvarTypeD FT.readFields rev HM.consList].
    rewrite <-app_assoc;cbn[List.app];replace(d+S n)with(S d+n)by lia;exact hg.
Qed.
Theorem from_variables:forall n e vars fvs tail,openPisAtFvars n e(length vars)=Some(fvs,tail)->forall rho,
  ParameterContextBridge.FramedType cval env phi(ContextOf vars)(length vars)e->Sat cval env phi(ContextOf vars)rho->forall xs,
  HM.SpineFit cval env phi rho(FT.readFields(length vars)(map fvarTypeD fvs))xs->
  ParameterContextBridge.FramedType cval env phi(ContextOf(vars++fvs))(length vars+n)tail /\
  Sat cval env phi(ContextOf(vars++fvs))(HM.consList xs rho).
Proof. intros;rewrite context_append;exact(residual _ _ _ _ _ H _ _ H0 H1 _ H2). Qed.
Theorem closed_type:forall e,hasFvar e=false->bvarBound e=0->
  (forall rho,WellDenoted cval env phi rho e /\IsTy(interp cval env phi rho e))->
  ParameterContextBridge.FramedType cval env phi [] 0 e.
Proof.
  intros e hc hb ht;split;[exact(SourceConstants.closed_frame 0 e hc hb)|split].
  - exact(proj1(ctx_nil_leaves cval env phi 0[]e eq_refl(SourceConstants.closed_leaves e hc))).
  - intros rho hs;split.
    + intros i ty hi;rewrite(SourceConstants.closed_leaves e hc)in hi;contradiction.
    + unfold FlatPositivityMono.TypeAt,readAt;rewrite closeN_of_no_fvar by exact hc;apply ht.
Qed.
Theorem parameters:forall n e fvs tail,
  hasFvar e=false->bvarBound e=0->
  (forall rho,WellDenoted cval env phi rho e /\IsTy(interp cval env phi rho e))->
  openPisAtFvars n e 0=Some(fvs,tail)->forall rho xs,
  HM.SpineFit cval env phi rho(FT.readFields 0(map fvarTypeD fvs))xs->
  ParameterContextBridge.FramedType cval env phi(ContextOf fvs)n tail /\Sat cval env phi(ContextOf fvs)(HM.consList xs rho).
Proof.
  intros n e fvs tail hc hb ht ho rho xs hf.
  pose proof(residual n e 0 fvs tail ho[]rho(closed_type e hc hb ht)I xs hf)as hh.
  rewrite app_nil_r in hh;exact hh.
Qed.
End Contexts.
End OpenCanonicalContext.
Print Assumptions OpenCanonicalContext.parameters.
