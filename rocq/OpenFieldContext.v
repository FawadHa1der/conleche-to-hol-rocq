(** Each actual opened field is read in its own justified source
    context. The context and annotation grading are derived from the framed
    telescope and preceding fitting arguments, rather than supplied for
    every field-check callback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono FlatTeleAcc SourceFrame SourceContext ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module OpenFieldContext.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono SourceFrame SourceContext.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem field:forall n e d fvs tail,openPisAtFvars n e d=Some(fvs,tail)->forall gamma rho,
  ParameterContextBridge.FramedType cval env phi gamma d e->Sat cval env phi gamma rho->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields d(map fvarTypeD fvs))xs->
  forall j fv,nth_error fvs j=Some fv->exists gamma',
    Frame(d+j)(fvarTypeD fv) /\CtxOkS cval env phi(d+j)gamma'(fvarTypeD fv) /\
    Sat cval env phi gamma'(HoleMonotonicity.consList(firstn j xs)rho) /\
    LeavesGr cval env phi(d+j)(fvarTypeD fv)(HoleMonotonicity.consList(firstn j xs)rho).
Proof.
  induction n;intros e d fvs tail ho gamma rho ht hs xs hfit j fv hj.
  - cbn[openPisAtFvars]in ho;inversion ho;subst fvs;destruct j;discriminate.
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[vs body]|]eqn:hnext;try discriminate;
      inversion ho;subst fvs tail.
    pose proof(ParameterContextBridge.domain cval env phi gamma d e1 e2 ht)as[hframe[hctx hsem]].
    destruct j as[|j].
    + cbn[nth_error]in hj;inversion hj;subst fv;rewrite Nat.add_0_r;exists gamma;split;[exact hframe|split;[exact hctx|split;[exact hs|]]].
      exact(proj1(hsem rho hs)).
    + destruct xs as[|x xs];[contradiction|].
      cbn[map fvarTypeD FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in hfit;destruct hfit as[hx hxs].
      assert(hsat:Sat cval env phi(readAt d e1::gamma)(push x rho)).
      { destruct(hsem rho hs)as[hgr[hw hty]];apply Sat_cons;repeat split;assumption. }
      destruct(IHn _ _ _ _ hnext(readAt d e1::gamma)(push x rho)
        (ParameterContextBridge.open_equal cval env phi gamma d e1 e1 e2 ht ltac:(intros;reflexivity))
        hsat xs hxs j fv hj)as[gamma' hg].
      exists gamma';replace(d+S j)with(S d+j)by lia;exact hg.
Qed.
End Contexts.
End OpenFieldContext.
Print Assumptions OpenFieldContext.field.
