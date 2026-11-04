(** Independent member-hole annotations are read in the parameter
    context. Lifting them across previously inserted holes supplies the
    exact canonical context required by source inference. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono SourceFrame SourceContext
  ParameterReading SourceVariableBindings HoleBindingSyntax OpenCanonicalContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoleSatisfaction.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceContext SourceVariableBindings.
Module HM:=HoleMonotonicity.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem lift_read:forall d ty,Frame d ty->forall extra rho,
  interp cval env phi(HM.consList extra rho)(readAt(d+length extra)ty)=interp cval env phi rho(readAt d ty).
Proof.
  intros d ty[hw[hb hl]]extra rho;unfold readAt;rewrite closeN_add by(exact(wscoped_range ty d hw)||lia).
  rewrite interp_liftN;apply interp_ext;apply ParameterTelescopeReading.shiftE_consList.
Qed.
Theorem lift_type:forall d ty,Frame d ty->forall extra rho,TypeAt cval env phi rho d ty->
  TypeAt cval env phi(HM.consList extra rho)(d+length extra)ty.
Proof.
  intros d ty hf extra rho[hw ht];split.
  - unfold readAt;rewrite closeN_add by(exact(wscoped_range ty d(proj1 hf))||destruct hf as[_[hb _]];lia).
    rewrite WellDenoted_liftN,(WellDenoted_ext cval env phi(closeN d 0 ty)(ParameterTelescopeReading.shiftE_consList extra rho));exact hw.
  - rewrite(lift_read d ty hf extra rho);exact ht.
Qed.
Theorem append:forall holes vars values rho,length values=length holes->
  Sat cval env phi(ContextOf vars)rho->
  (forall j h,nth_error holes j=Some h->exists ty,
    h=EFVar(length vars+j)ty /\Frame(length vars)ty /\TypeAt cval env phi rho(length vars)ty /\
    nth j values pt ∈ˢ interp cval env phi rho(readAt(length vars)ty))->
  Sat cval env phi(ContextOf(vars++holes))(HM.consList values rho).
Proof.
  induction holes as[|h holes ih];intros vars[|x xs]rho hlen hs hh;cbn[length]in hlen;try discriminate.
  - rewrite app_nil_r;exact hs.
  - destruct(hh 0 h eq_refl)as[ty[he[hframe[ht hx]]]];rewrite Nat.add_0_r in he;subst h.
    assert(hnext:Sat cval env phi(ContextOf(vars++[EFVar(length vars)ty]))(push x rho)).
    { rewrite OpenCanonicalContext.context_snoc;apply Sat_cons;repeat split;try exact hs;try exact(proj1 ht);try exact(proj2 ht);exact hx. }
    replace(vars++EFVar(length vars)ty::holes)with((vars++[EFVar(length vars)ty])++holes)by(rewrite <-app_assoc;reflexivity).
    cbn[HM.consList];apply ih;[lia|exact hnext|].
    intros j h hj;destruct(hh(S j)h hj)as[t[he[hft[htt hxt]]]];exists t.
    rewrite length_app;cbn[length];split;[replace(length vars+1+j)with(length vars+S j)by lia;exact he|split].
    + apply(HoleBindingSyntax.frame_mono(length vars));[lia|exact hft].
    + split;[exact(lift_type(length vars)t hft[x]rho htt)|].
      pose proof(lift_read(length vars)t hft[x]rho)as hr;cbn[length HM.consList]in hr;rewrite hr;exact hxt.
Qed.
End Contexts.
End SourceHoleSatisfaction.
Print Assumptions SourceHoleSatisfaction.append.
