(** A stored closed telescope fits the same semantic argument vector at
    every ambient frame. This transports actual source certificates to
    the fixed base frame used by constructed former and recursor values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity SpineModel DeclaredCrestReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTelescopeFrames.
Import BlockInstallation BlockPositivity.
Section Frames.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem bounded:forall xs T n rho target rest,
  bvarBound T<=n->(forall i,i<n->rho i=target i)->
  SpineModel.TeleFit cval env phi rho T xs rest->
  SpineModel.TeleFit cval env phi target T xs rest.
Proof.
  induction xs as[|x xs ih];intros T n rho target rest hb he hf.
  - apply SpineModel.fit_nil_inv in hf;subst rest.
    rewrite(DeclaredConstructorReading.interp_range_ext cval env phi T n hb rho target he);constructor.
  - inversion hf as[|rho' A B a args result ha hfit];subst.
    cbn[bvarBound]in hb;constructor.
    + rewrite <-(DeclaredConstructorReading.interp_range_ext cval env phi A n ltac:(lia)rho target he);exact ha.
    + apply(ih B(S n)(push x rho)(push x target)rest);[lia| |exact hfit].
      intros[|i]hi;[reflexivity|apply he;lia].
Qed.
Theorem closed:forall T,bvarBound T=0->forall xs rho target rest,
  SpineModel.TeleFit cval env phi rho T xs rest<->SpineModel.TeleFit cval env phi target T xs rest.
Proof.
  intros T hb xs rho target rest;split;intro hf.
  - exact(bounded xs T 0 rho target rest ltac:(lia)ltac:(intros i hi;lia)hf).
  - exact(bounded xs T 0 target rho rest ltac:(lia)ltac:(intros i hi;lia)hf).
Qed.
End Frames.
End SourceTelescopeFrames.
Print Assumptions SourceTelescopeFrames.closed.
